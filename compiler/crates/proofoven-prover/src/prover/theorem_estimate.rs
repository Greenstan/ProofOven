use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Span, Spanned, Stmt, TheoremHeaders, TopDecl};

use crate::bound_algebra::{canonical_assump_name, format_expr_compact, BoundExpr};
use crate::estimator::{
    check_estimator_family_mismatch,
    curve_order_bits,
    estimate_theorem_with_issues_forked,
    RefineProfile,
};
use crate::types::{ComplexityEstimate, HopStatus};

use super::context::ProofContext;
use super::theorem_headers::HeaderCheckOutput;
use super::theorem::TheoremAccum;
use super::helpers_builtins::split_assump_base_and_params;
use super::helpers_params::scoped_decls_for_theorem;

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn estimate_theorem_complexity(
        &self,
        name: &str,
        is_lemma: bool,
        headers: &TheoremHeaders,
        inline_refine: &[Spanned<Stmt>],
        span: Span,
        hdr: &HeaderCheckOutput,
        scheme_notion_ctx_ref: Option<(&str, &str, bool)>,
        summed_bound: &BoundExpr,
        effective_bound: &BoundExpr,
        bound_algebra_valid: &mut bool,
        acc: &mut TheoremAccum,
    ) -> (Option<ComplexityEstimate>, bool) {
        let assuming_only = &hdr.assuming_only;
        let flattened_assuming_exprs = &hdr.flattened_assuming_exprs;
        let hops = &acc.hops;
        let admit_count = acc.admit_count;
        let has_failure = &mut acc.has_failure;
        let has_underbaked = &mut acc.has_underbaked;
        let forked_assumptions = &acc.forked_assumptions;
        let diags = &mut acc.diags;
        // Concrete complexity estimate (always for theorems; for lemmas only if explicitly refined).
        let has_refine = !inline_refine.is_empty() || self.refine_map.contains_key(name);
        let mut est_has_hard_issue = false;
        let complexity = if !is_lemma || has_refine {
            let mut profile = if !inline_refine.is_empty() {
                RefineProfile::from_refine_stmts(inline_refine, &self.ir.ast.source)
            } else {
                self.refine_map.get(name).cloned().unwrap_or_default()
            };
            let (scoped_decls, scoped_items) = scoped_decls_for_theorem(&self.ir.ast.items, span);
            let scope_mod = scoped_items
                .iter()
                .rev()
                .find_map(|item| match &item.node {
                    TopDecl::Module { name, .. } => Some(name.as_str()),
                    _ => None,
                })
                .unwrap_or("");
            let scoped_num_env =
                crate::assumption_resolve::build_scoped_numeric_env(&scoped_items, scope_mod);
            for (k, v) in scoped_num_env {
                profile.numeric_env.insert(k, v);
            }
            profile.merge_from_decl_defaults(&scoped_decls);
            self.register_resolved_notion_assumptions_in_profile(headers, &mut profile);
            if self.has_quantum_threat_in_scope(headers) {
                profile.quantum_target = true;
            }

            let mut resolve_headers = headers.clone();
            resolve_headers.assuming = flattened_assuming_exprs.clone();
            let resolution = crate::assumption_resolve::resolve_assumptions(
                &scoped_items,
                &resolve_headers,
                &profile,
            );
            let mut seen_issues: BTreeSet<(String, String, String)> = BTreeSet::new();
            for issue in &resolution.issues {
                let kind_key = match issue.kind {
                    crate::assumption_resolve::ResolutionIssueKind::UnresolvedArg => "unresolved",
                    crate::assumption_resolve::ResolutionIssueKind::UserDefinedPrimitive => {
                        "user_defined"
                    }
                };
                if !seen_issues.insert((
                    issue.assumption.clone(),
                    kind_key.to_string(),
                    issue.arg.clone(),
                )) {
                    continue;
                }
                let issue_span = headers
                    .assuming
                    .iter()
                    .find(|a| {
                        canonical_assump_name(&format_expr_compact(&a.node))
                            == issue.assumption
                    })
                    .map(|a| a.span)
                    .unwrap_or(span);
                match issue.kind {
                    crate::assumption_resolve::ResolutionIssueKind::UnresolvedArg => {
                        *has_underbaked = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_UNKNOWN_ASSUMPTION_ARG",
                                OvenVerdict::Underbaked,
                                issue_span,
                                format!(
                                    "{} '{name}' assumes '{}' whose argument '{}' does not resolve to a stdlib primitive, declared algebra/curve, or in-scope scheme/fn/stub/parameter",
                                    if is_lemma { "lemma" } else { "theorem" },
                                    issue.assumption,
                                    issue.arg
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(
                                "Name a catalogued stdlib primitive (e.g. `AES128`, `Curve.P256`) or declare the primitive/scheme the assumption is about.",
                            ),
                        );
                    }
                    crate::assumption_resolve::ResolutionIssueKind::UserDefinedPrimitive => {
                        let deps_note = if issue.deps.is_empty() {
                            String::new()
                        } else {
                            format!(" (transitively calls: {})", issue.deps.join(", "))
                        };
                        diags.push(
                            DiagnosticEnvelope::warning(
                                "W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE",
                                issue_span,
                                format!(
                                    "{} '{name}' assumes '{}' about user-defined primitive '{}'{}: its bit-security estimate is generic and conditional, not catalogued",
                                    if is_lemma { "lemma" } else { "theorem" },
                                    issue.assumption,
                                    issue.arg,
                                    deps_note
                                ),
                            )
                            .with_repair(
                                "Base the assumption on a catalogued stdlib primitive, or prove the user primitive secure by reduction.",
                            ),
                        );
                    }
                }
            }
            profile.resolved_assumptions = resolution.resolved;
            profile.scheme_key_bits = resolution.scheme_key_bits;
            profile.scheme_hash_out_bits = resolution.scheme_hash_out_bits;
            let claims_mac_or_int_ctxt = {
                let is_mac_notion = |s: &str| {
                    let base = s.split('(').next().unwrap_or(s).trim();
                    matches!(
                        proofoven_ir::assumptions::normalize_ident_key(base).as_str(),
                        "eufcma" | "sufcma" | "intctxt"
                    )
                };
                scheme_notion_ctx_ref.is_some_and(|(_, notion, _)| is_mac_notion(notion))
                    || assuming_only.iter().any(|a| is_mac_notion(a))
                    || effective_bound
                        .adv_terms
                        .keys()
                        .any(|k| is_mac_notion(&k.name))
            };
            if claims_mac_or_int_ctxt {
                profile.scheme_mac_tag_bits = resolution.scheme_mac_tag_bits;
            }

            // FAM-27 (DS:EXT-GW5-47): Bound algebra assumes all symbolic hybrid/query
            // multipliers satisfy `>= 1`. Reject `delta < 1` (or any referenced multiplier `< 1`)
            // so `0.5 * Adv` can never discharge `1 * Adv`.
            if let Some((bad_var, bad_val)) = crate::estimator::first_sub_unit_bound_multiplier(
                summed_bound,
                effective_bound,
                &profile,
            ) {
                *bound_algebra_valid = false;
                *has_underbaked = true;
                if !profile.invalid_profile_params.iter().any(|(k, _)| {
                    proofoven_ir::assumptions::normalize_ident_key(k)
                        == proofoven_ir::assumptions::normalize_ident_key(&bad_var)
                }) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "theorem '{name}' sets symbolic multiplier '{bad_var} = {bad_val}' (< 1); bound algebra requires all hybrid/query multipliers >= 1"
                            ),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair(format!(
                            "Set `{bad_var}` in `refine ... profile:` to a finite value >= 1."
                        )),
                    );
                }
            }

            // Step 1 — Warn on ambiguous bare integer `PrimeOrderGroup(N)` parameters.
            for (alg_name, num, alg_span) in &profile.algebra_ambiguous_bare_ints {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_ALGEBRA_AMBIGUOUS_PARAM",
                        *alg_span,
                        format!(
                            "algebra '{alg_name}' uses ambiguous bare integer `PrimeOrderGroup({num:.0})`; specify `order_bits = {num:.0}` or `secparam = lambda`"
                        ),
                    )
                    .with_repair(format!(
                        "Replace `PrimeOrderGroup({num:.0})` with `PrimeOrderGroup(order_bits = {num:.0})` or `PrimeOrderGroup(secparam = lambda)`."
                    )),
                );
            }

            // Step 1 — Cross-check `PrimeOrderGroup(order_bits = N)` against `refine params: G = Curve.<X>`,
            // scoped strictly to algebras referenced by this theorem's assumptions/bound.
            if !profile.algebra_order_bits_by_name.is_empty() {
                let mut ref_args: Vec<String> = Vec::new();
                for assump in assuming_only
                    .iter()
                    .map(String::as_str)
                    .chain(effective_bound.adv_terms.keys().map(|k| k.name.as_str()))
                {
                    let (_, parsed_args) = crate::estimator::parse_assumption_parts(assump);
                    for a in parsed_args {
                        let v = a.split_once('=').map(|(_, val)| val.trim()).unwrap_or(a.trim());
                        if !v.is_empty() {
                            ref_args.push(v.to_string());
                        }
                    }
                }
                let mut checked_algs: BTreeSet<String> = BTreeSet::new();
                for arg in &ref_args {
                    let norm_arg = proofoven_ir::assumptions::normalize_ident_key(arg);
                    let suffix = arg.rsplit_once('.').map(|(_, s)| s);
                    let norm_suf = suffix.map(proofoven_ir::assumptions::normalize_ident_key);
                    let matched_alg = profile
                        .algebra_order_bits_by_name
                        .iter()
                        .find(|(k, _)| {
                            k.as_str() == arg.as_str()
                                || proofoven_ir::assumptions::normalize_ident_key(k) == norm_arg
                                || suffix.is_some_and(|s| k.as_str() == s)
                                || norm_suf.as_deref().is_some_and(|ns| {
                                    proofoven_ir::assumptions::normalize_ident_key(k) == ns
                                })
                        });
                    let Some((alg_name, &order_bits)) = matched_alg else {
                        continue;
                    };
                    if !checked_algs.insert(alg_name.clone()) {
                        continue;
                    }
                    let explicit_curve = profile
                        .explicit_algebraic_params
                        .get(&norm_arg)
                        .or_else(|| {
                            norm_suf
                                .as_deref()
                                .and_then(|ns| profile.explicit_algebraic_params.get(ns))
                        })
                        .or_else(|| profile.explicit_algebraic_params.get("g"))
                        .map(String::as_str);
                    let group_param = explicit_curve
                        .filter(|raw| curve_order_bits(raw).is_some())
                        .or_else(|| {
                            let other_alg_bound =
                                profile.explicit_algebraic_params.iter().any(|(k, v)| {
                                    k != &norm_arg
                                        && norm_suf.as_deref() != Some(k.as_str())
                                        && k.as_str() != "g"
                                        && curve_order_bits(v).is_some()
                                });
                            if other_alg_bound {
                                None
                            } else {
                                profile.group_param.as_deref()
                            }
                        });
                    if let Some(gp) = group_param
                        && let Some(curve_bits) = curve_order_bits(gp)
                        && (order_bits - curve_bits).abs() > 8.0
                    {
                        *has_underbaked = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_REFINE_PARAM_MISMATCH",
                                OvenVerdict::Underbaked,
                                span,
                                format!(
                                    "theorem '{name}' refines group '{alg_name}' to '{gp}' (~{curve_bits:.0}-bit order) which contradicts algebra `order_bits = {order_bits:.0}`"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Align `PrimeOrderGroup(order_bits = {curve_bits:.0})` or `PrimeOrderGroup(secparam = lambda)` with `params: {alg_name} = {gp}`."
                            )),
                        );
                    }
                }
            }

            // Validate every `refine ... estimators:` entry:
            // 1) Reject unknown/undeclared assumption keys (`E_PROVER_UNKNOWN_ASSUMPTION`, Underbaked).
            // 2) Reject mismatched estimator families (`E_REFINE_PARAM_MISMATCH`, Underbaked),
            //    e.g. `DDH(G) = CoreSVP`, `RSA = CoreSVP`, or `MLWE = PollardRho`.
            for (est_key, est_spec) in &profile.estimators {
                let cname = canonical_assump_name(est_key);
                if !cname.is_empty() && !self.is_resolved_assumption(&cname) {
                    *has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "refine estimators for {} '{name}' maps unknown assumption '{cname}' = '{est_spec}' (not declared in scope or registered in std.assump)",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope or use a standard assumption from `std.assump.*`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                } else if let Some(mismatch_msg) = check_estimator_family_mismatch(est_key, est_spec)
                {
                    *has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "refine estimators for {} '{name}': {mismatch_msg}",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair(format!(
                            "Assign an estimator matching the cryptographic family of '{est_key}'."
                        )),
                    );
                }
            }

            profile.bound_missing = headers.bound.is_none() && summed_bound.is_zero();
            let had_underbaked_before_est = *has_underbaked;
            let (mut est, est_issues) = estimate_theorem_with_issues_forked(
                name,
                effective_bound,
                &profile,
                self.cfg,
                forked_assumptions,
            );
            est_has_hard_issue = !est_issues.is_empty();
            let issue_span = headers
                .bound
                .as_ref()
                .map(|b| b.span)
                .unwrap_or(span);
            for issue in est_issues {
                if issue.verdict == OvenVerdict::Burnt {
                    *has_failure = true;
                } else if issue.verdict == OvenVerdict::Underbaked {
                    *has_underbaked = true;
                }
                diags.push(
                    DiagnosticEnvelope::error(
                        issue.code,
                        issue.verdict,
                        issue_span,
                        issue.message,
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(issue.repair),
                );
            }
            for hop in hops {
                let label = match hop.status {
                    HopStatus::Admitted => Some(format!(
                        "admitted hop {} ~> {}",
                        hop.from_game, hop.to_game
                    )),
                    HopStatus::Inconclusive => Some(format!(
                        "inconclusive hop {} ~> {}",
                        hop.from_game, hop.to_game
                    )),
                    _ => None,
                };
                if let Some(label) = label
                    && !est.conditional_on.iter().any(|x| x == &label)
                {
                    est.conditional_on.push(label);
                }
            }
            for d in diags.iter() {
                if d.code == "W_PROVER_OPAQUE_REDUCTION" {
                    let label = format!("opaque hop: {}", d.message);
                    if !est.conditional_on.iter().any(|x| x == &label) {
                        est.conditional_on.push(label);
                    }
                }
            }
            if (*has_failure || *has_underbaked || admit_count > 0)
                && est.conditional_on.is_empty()
            {
                let msg = if !*has_failure
                    && !had_underbaked_before_est
                    && admit_count == 0
                    && est_has_hard_issue
                {
                    "invalid or mismatched profile/parameter configuration"
                } else {
                    "unverified proof step(s): admitted or unchecked tactics"
                };
                est.conditional_on.push(msg.to_string());
            }
            Some(est)
        } else {
            None
        };
        (complexity, est_has_hard_issue)
    }
}

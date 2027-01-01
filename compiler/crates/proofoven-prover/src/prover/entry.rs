use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_syntax::{Level, TopDecl};

use crate::bound_algebra::{canonical_assump_name, format_expr_compact};
use crate::types::{ComplexityEstimate, ProverConfig, ProverReport, TheoremProofReport};

use super::context::ProofContext;
use super::helpers_decls::scoped_key;
use super::helpers_builtins::{split_assump_base_and_params, combine_verdict};

pub fn prove_ir(ir: &TypedIr, cfg: &ProverConfig) -> ProverReport {
    let ctx = ProofContext::build(ir, cfg);
    let mut all_diags = Vec::new();
    let mut overall_verdict = OvenVerdict::Baked;
    let mut checked_simulators = BTreeSet::new();

    // PRF-15: Validate every `TopDecl::Reduction` has a `for <Assumption>` clause and non-empty body/methods.
    for decl in &ctx.all_decls {
        if let TopDecl::Reduction {
            name,
            assumption,
            body,
            methods,
            ..
        } = &decl.node
        {
            let empty_body = body.is_empty() && methods.is_empty();
            if assumption.is_none() || empty_body {
                let reason = if assumption.is_none() && empty_body {
                    "missing `for <Assumption>` target and empty reduction body"
                } else if assumption.is_none() {
                    "missing `for <Assumption>` target"
                } else {
                    "empty reduction body"
                };
                overall_verdict = combine_verdict(overall_verdict, OvenVerdict::Underbaked);
                all_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_INVALID_REDUCTION",
                        OvenVerdict::Underbaked,
                        decl.span,
                        format!("reduction '{name}' is invalid: {reason}"),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(format!(
                        "Specify `reduction {name}(ch) for <Assumption>:` with a non-empty body."
                    )),
                );
            }
        }
    }

    // Spec 14 PRF-06: Validate protocol-level `assuming` clauses against declared/imported/std assumptions.
    for decl in &ctx.all_decls {
        if let TopDecl::Protocol {
            name, assuming, ..
        } = &decl.node
        {
            for a in assuming {
                let cname = canonical_assump_name(&format_expr_compact(&a.node));
                if !cname.is_empty() && !ctx.is_resolved_assumption(&cname) {
                    overall_verdict = combine_verdict(overall_verdict, OvenVerdict::Underbaked);
                    all_diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            a.span,
                            format!(
                                "protocol '{name}' assumes unknown assumption '{cname}' (not declared in scope or registered in std.assump)"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope or use a standard assumption from `std.assump.*`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                }
            }
        }
    }

    // PRF-22: Two-pass verification — verify all `TopDecl::Lemma` declarations first so theorems
    // (in any source order) know whether every cited lemma was actually proved without gaps/admits.
    let mut ordered_reports: Vec<Option<TheoremProofReport>> = vec![None; ctx.all_decls.len()];
    let mut lemma_proved: BTreeMap<String, bool> = BTreeMap::new();
    let mut lemma_verdicts: BTreeMap<String, OvenVerdict> = BTreeMap::new();

    for (idx, decl) in ctx.all_decls.iter().enumerate() {
        if let TopDecl::Lemma {
            name,
            headers,
            proof,
            ..
        } = &decl.node
        {
            let cur_scope = ctx.decl_scopes[idx].as_str();
            let report = ctx.verify_decl(
                name,
                true,
                cur_scope,
                headers,
                proof,
                &[],
                decl.span,
                &lemma_proved,
                &lemma_verdicts,
                &mut checked_simulators,
            );
            let proved_ok = report.verdict == OvenVerdict::Baked && report.admit_count == 0;
            let lkey = scoped_key(cur_scope, name);
            lemma_proved.insert(lkey.clone(), proved_ok);
            lemma_verdicts.insert(lkey, report.verdict);
            overall_verdict = combine_verdict(overall_verdict, report.verdict);
            all_diags.extend(report.diagnostics.clone());
            ordered_reports[idx] = Some(report);
        }
    }

    for (idx, decl) in ctx.all_decls.iter().enumerate() {
        if let TopDecl::Theorem {
            name,
            headers,
            proof,
            refine,
            ..
        } = &decl.node
        {
            let cur_scope = ctx.decl_scopes[idx].as_str();
            let report = ctx.verify_decl(
                name,
                false,
                cur_scope,
                headers,
                proof,
                refine,
                decl.span,
                &lemma_proved,
                &lemma_verdicts,
                &mut checked_simulators,
            );
            overall_verdict = combine_verdict(overall_verdict, report.verdict);
            all_diags.extend(report.diagnostics.clone());
            ordered_reports[idx] = Some(report);
        }
    }

    let theorems: Vec<TheoremProofReport> = ordered_reports.into_iter().flatten().collect();

    // Also inspect any standalone `simulator` declarations not referenced by a `case corrupt(...)`.
    for (sim_name, (sim_span, sim_body)) in &ctx.simulators {
        if checked_simulators.contains(sim_name) {
            continue;
        }
        let corrupted = ctx.infer_corrupted_parties_from_sim_name(sim_name);
        let mut sim_diags = Vec::new();
        let mut sim_fail = false;
        let mut local_bound = BTreeSet::new();
        let target_func = ctx.simulator_targets.get(sim_name).map(|(_, f)| f.as_str());
        ctx.check_stmts_secret_escape(
            sim_body,
            &format!("simulator {sim_name}"),
            &corrupted,
            target_func,
            &mut local_bound,
            &mut sim_fail,
            &mut sim_diags,
        );
        if sim_fail {
            overall_verdict = combine_verdict(overall_verdict, OvenVerdict::Burnt);
            if sim_diags.is_empty() {
                sim_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_SECRET_ESCAPE",
                        OvenVerdict::Burnt,
                        *sim_span,
                        format!("simulator '{sim_name}' accesses honest secret state"),
                    )
                    .with_cause(BurnCause::SecretEscape),
                );
            }
            all_diags.extend(sim_diags);
        }
    }

    // Pillar 6.1c / L3 rejection-loop termination check (`MUT-REJECT-NONTERM`):
    // At L3 (or strict_l3), `while` / `loop` blocks MUST carry `@ expected_iters(...)`
    // or a `decreases` termination witness on their enclosing `fn`.
    if ir.level == Level::L3 || cfg.strict_l3 {
        ctx.check_l3_loop_termination(&mut overall_verdict, &mut all_diags);
    }

    ProverReport {
        verdict: overall_verdict,
        theorems,
        diagnostics: all_diags,
    }
}

pub fn estimate_ir(ir: &TypedIr, cfg: &ProverConfig) -> Vec<ComplexityEstimate> {
    // Use the exact same verification/estimation path as `oven bake` so the CLI
    // commands always agree on values and `conditional_on` dependencies.
    prove_ir(ir, cfg)
        .theorems
        .into_iter()
        .filter_map(|t| t.complexity)
        .collect()
}


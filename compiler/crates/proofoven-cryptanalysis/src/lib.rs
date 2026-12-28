#![forbid(unsafe_code)]

pub mod classical;
pub mod plugin_registry;
pub mod proto_falsify;
pub mod reduction_falsify;
#[cfg(not(target_arch = "wasm32"))]
pub mod smt_z3;
pub mod symbolic_msr;
pub mod symmetric_trails;
pub mod targeted;
pub mod targeted_keys;
pub mod targeted_oven;
pub mod trace_equiv;
pub mod witness;
pub mod zk_detectors;

pub use proofoven_eval;
pub use proofoven_ir;
pub use proofoven_syntax;
pub use symbolic_msr::{
    analyze_ir_symbolic, lower_ir_to_msr_models, unify, unify_equational, verify_horn_secrecy,
    verify_msr_protocol, DerivationStep, HornBudget, HornClause, HornFact, LoweredProtocolModel,
    MsrBudget, MsrFact, MsrInitialState, MsrRule, MsrTraceStep, MsrVerdict, Subst,
    SymbolicProtocolReport, SymbolicVerdict, Term, TraceProperty,
};
pub use trace_equiv::{
    check_static_equivalence, lower_oven_pair_to_biprocess, lower_oven_to_biprocess,
    reexecute_distinguishing_trace, verify_oven_pair_trace_equiv, verify_oven_trace_equiv,
    verify_trace_equivalence, BiAction, BiProcess, BiTerm, BiThread, CcsaProtocolModel,
    DistinguishKind, DistinguishingTrace, EquivBudget, EquivVerdict, Recipe, RecipeEvalError,
    RecipeTest, StaticDiffWitness, StaticEquivResult, TraceStep,
};
pub use witness::{
    witness_refutes_claim, AccessModel, AnalysisReport, AttackGoal, AttackWitness,
    EpistemicHorizonReceipt,
};
pub use targeted::{
    audit_targets, select_key, AttackBudget, AuditPolicy, CheckResult, CheckStatus,
    ConcreteAuditReport, ConcreteTarget, KeyCandidate, KeySelectionReport, SelectionPolicy,
    TargetAuditReport,
};

use proofoven_ir::{OvenVerdict, TypedIr};

/// Run the Phase 1 L1 falsifier, classical cryptanalysis triggers, protocol/ZKP detectors,
/// and exact-rational finite-domain reduction falsifier over a lowered `TypedIr`.
pub fn run_l1_falsifier(ir: &TypedIr) -> AnalysisReport {
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();

    let proto_res = proto_falsify::falsify_protocols(ir);
    witnesses.extend(proto_res.witnesses);
    diagnostics.extend(proto_res.extra_diagnostics);

    let red_witnesses = reduction_falsify::falsify_reductions(ir);
    witnesses.extend(red_witnesses);

    // Zero False-Positive Contract: retain independently re-executed witnesses,
    // plus explicitly labeled static AST protocol heuristics (`PROTO-*` / `NONCE-REUSE`)
    // which honestly report `reexecuted_verified: false`.
    witnesses.retain(|w| {
        w.reexecuted_verified
            || w.attack_id.starts_with("PROTO-")
            || w.attack_id == "NONCE-REUSE"
    });

    // Prepend witness diagnostics so every verified witness appears in `report.diagnostics`.
    let mut all_diags: Vec<_> = witnesses.iter().map(|w| w.diagnostic.clone()).collect();
    all_diags.extend(diagnostics);

    let verdict = if witnesses
        .iter()
        .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt)
    {
        OvenVerdict::Burnt
    } else if all_diags
        .iter()
        .any(|d| d.verdict_impact == OvenVerdict::Burnt)
    {
        OvenVerdict::Burnt
    } else if all_diags
        .iter()
        .any(|d| d.verdict_impact == OvenVerdict::BurntWeak)
    {
        OvenVerdict::BurntWeak
    } else if all_diags
        .iter()
        .any(|d| d.verdict_impact == OvenVerdict::Underbaked)
    {
        OvenVerdict::Underbaked
    } else if ir.theorem_items.iter().any(|t| t.admit_count > 0) {
        OvenVerdict::ParBaked
    } else {
        OvenVerdict::Baked
    };

    let cipher_count = ir.bitword_items.len() + ir.alglatq_items.len();
    let horizon = EpistemicHorizonReceipt::for_l1(
        !witnesses.is_empty(),
        ir.proto_items.len(),
        ir.theorem_items.len(),
        cipher_count,
    );

    AnalysisReport {
        verdict,
        witnesses,
        diagnostics: all_diags,
        horizon,
    }
}

/// Format a concise human-readable summary of an `AnalysisReport` (Burnt forensics or horizon receipt).
pub fn attack_summary(report: &AnalysisReport) -> String {
    let mut out = String::new();
    out.push_str(&format!("Verdict: {}\n", report.verdict.label()));

    if report.witnesses.is_empty() {
        out.push_str(&format!("Status:  {}\n", report.horizon.verdict_label));
        out.push_str(&format!("Horizon: {}\n", report.horizon.horizon_bounds));
        out.push_str("Unmodeled classes:\n");
        for cls in &report.horizon.unmodeled_classes {
            out.push_str(&format!("  - {cls}\n"));
        }
        return out;
    }

    out.push_str(&format!(
        "Verified Attack Witnesses: {}\n",
        report.witnesses.len()
    ));
    for (i, w) in report.witnesses.iter().enumerate() {
        out.push_str(&format!(
            "\n#{}: [{} | {}] target=`{}`\n",
            i + 1,
            w.attack_id,
            w.attack_class,
            w.target_name,
        ));
        if let Some(goal) = w.goal {
            out.push_str(&format!("  Goal:     {goal}\n"));
        }
        if let Some(access) = w.access_model {
            out.push_str(&format!("  Access:   {access}\n"));
        }
        if let Some(q) = w.queries {
            if let Some(bytes) = w.data_bytes {
                out.push_str(&format!("  Queries:  {q} ({bytes} bytes)\n"));
            } else {
                out.push_str(&format!("  Queries:  {q}\n"));
            }
        }
        out.push_str(&format!(
            "  Verified: {}\n",
            if w.reexecuted_verified {
                "yes (re-executed)"
            } else {
                "no (static AST heuristic)"
            }
        ));
        out.push_str(&format!("  Code:     {}\n", w.diagnostic.code));
        out.push_str(&format!("  Summary:  {}\n", w.summary));
        if let Some(sec) = &w.recovered_secret {
            out.push_str(&format!("  Secret:   {sec}\n"));
        }
        if let Some(adv) = w.observed_advantage {
            if let Some(bound) = w.claimed_bound {
                out.push_str(&format!("  Adv:      {adv:.4} (claimed bound: {bound:.4})\n"));
            } else {
                out.push_str(&format!("  Adv:      {adv:.4}\n"));
            }
        }
        for step in &w.trace_steps {
            out.push_str(&format!("    -> {step}\n"));
        }
        if !w.repair_recipe.is_empty() {
            out.push_str("  Repair:\n");
            for tip in &w.repair_recipe {
                out.push_str(&format!("    * {tip}\n"));
            }
        }
    }

    out
}

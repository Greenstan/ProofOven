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

/// Attack-probe RNG policy (Spec 16 D4).
///
/// By default every run draws a fresh seed from OS entropy.  Callers that need
/// reproducibility (CLI `--seed <n>`, tests) use `AttackOptions::with_seed`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AttackOptions {
    pub seed: u64,
    /// `true` only when the seed was explicitly chosen by the caller, never for
    /// the default OS-entropy draw.
    pub deterministic: bool,
}

impl AttackOptions {
    /// Draw a fresh 64-bit seed from OS entropy (default for `oven attack`/`bake`).
    pub fn os_entropy() -> Self {
        let opts = proofoven_eval::EvalOptions::default().with_os_entropy();
        let seed = match opts.seed_bytes {
            Some(bytes) => u64::from_le_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]),
            None => opts.seed,
        };
        Self {
            seed,
            deterministic: false,
        }
    }

    /// Reproducible mode with an explicit seed (`--seed <n>` or unit tests).
    pub fn with_seed(seed: u64) -> Self {
        Self {
            seed,
            deterministic: true,
        }
    }
}

impl Default for AttackOptions {
    fn default() -> Self {
        Self::os_entropy()
    }
}

/// Run the Phase 1 L1 falsifier, classical cryptanalysis triggers, protocol/ZKP detectors,
/// and exact-rational finite-domain reduction falsifier over a lowered `TypedIr`.
pub fn run_l1_falsifier(ir: &TypedIr) -> AnalysisReport {
    run_l1_falsifier_with_options(ir, AttackOptions::default())
}

/// Run the L1 falsifier with an explicit attack-probe RNG policy.
pub fn run_l1_falsifier_with_options(ir: &TypedIr, attack_opts: AttackOptions) -> AnalysisReport {
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();

    let proto_res = proto_falsify::falsify_protocols_with_options(ir, attack_opts);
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

    let has_inconclusive = all_diags
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    let has_claims = !ir.theorem_items.is_empty()
        || !ir.zktx_items.is_empty()
        || ir.proto_items.iter().any(|p| {
            p.realizes.is_some() || p.threat.is_some() || !p.assuming.is_empty()
        });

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
    } else if has_inconclusive
        || all_diags
            .iter()
            .any(|d| d.verdict_impact == OvenVerdict::Underbaked)
    {
        OvenVerdict::Underbaked
    } else if ir.theorem_items.iter().any(|t| t.admit_count > 0) {
        OvenVerdict::ParBaked
    } else if !has_claims {
        OvenVerdict::NoClaims
    } else {
        // Bounded L1 falsification cannot prove security; never award `OvenVerdict::Baked`.
        OvenVerdict::Underbaked
    };

    let cipher_count = ir.bitword_items.len() + ir.alglatq_items.len();
    let has_verified = witnesses.iter().any(|w| w.reexecuted_verified);
    let has_suspected = witnesses.iter().any(|w| !w.reexecuted_verified);
    let horizon = EpistemicHorizonReceipt::for_l1_with_status(
        has_verified,
        has_suspected,
        has_inconclusive,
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

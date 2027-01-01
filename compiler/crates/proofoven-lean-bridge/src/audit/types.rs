//! Pinned Lean 4 audit constants, manifests, and Lean literal formatting helpers.

/// Canonical rewrite rule count enforced across `proofoven-rewrite::all_rules()`,
/// `ProofOven.Kernel.CryptoExpr.canonicalRuleTable`, and `RewriteSoundness.lean`.
pub const EXPECTED_REWRITE_RULE_COUNT: usize = 153;

/// Pinned core kernel certificate checkers audited directly inside the kernel-replayed
/// Lean 4 `Environment` (`RT3-4-1` + Opus R2 hardening: independent of editable `AxiomAudit.lean`).
/// Each checker must exist as a `.defnInfo` and pass structural non-degeneracy inspection
/// (rejecting constant `fun _ => true`/`false`, reflexive `==`/`!=`, constant-branch `match`/`if`,
/// and wrapper indirections).
pub(crate) const PINNED_KERNEL_CHECKERS: &[&str] = &[
    "ProofOven.Kernel.CoreV3.checkReductionCertV3",
    "ProofOven.Kernel.CoreV3.checkEquivSteps",
    "ProofOven.Kernel.CoreV3.checkIdealHalf",
    "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3",
    "ProofOven.Kernel.CoreV3Sim.checkSimCertV3",
    "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    "ProofOven.Kernel.CoreV3Correct.checkProof",
    "ProofOven.Kernel.checkHopChain",
    "ProofOven.Kernel.checkCryptoExprHopChain",
    "ProofOven.Kernel.checkHopChainV2",
    "ProofOven.Kernel.Lrat.checkLrat",
    "ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps",
    "ProofOven.Kernel.CryptoExpr.matchPat",
    "ProofOven.Kernel.CryptoExpr.applyRuleRoot",
    "ProofOven.Kernel.CryptoExpr.applyRuleAt",
    "ProofOven.Kernel.TreeForking.checkTreeForkingClaim",
];

/// Pinned `(soundness_theorem, paired_checker)` manifest audited directly in the kernel-replayed
/// Lean 4 `Environment`. Every entry must exist as a `.thmInfo`, reference its paired checker in
/// its hypotheses, have a non-trivial non-tautological domain-bearing conclusion, and contain no
/// absurd hypotheses (`False`, `true = false`, etc.).
pub(crate) const PINNED_KERNEL_SOUNDNESS_THEOREMS: &[(&str, &str)] = &[
    (
        "ProofOven.Kernel.CoreV3.checkReductionCertV3_sound",
        "ProofOven.Kernel.CoreV3.checkReductionCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3.checkReductionCertV3_ddh_linked_sound",
        "ProofOven.Kernel.CoreV3.checkReductionCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3.checkEquivSteps_sound",
        "ProofOven.Kernel.CoreV3.checkEquivSteps",
    ),
    (
        "ProofOven.Kernel.CoreV3.checkIdealHalf_sound",
        "ProofOven.Kernel.CoreV3.checkIdealHalf",
    ),
    (
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_sound",
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_unified_sound",
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Sim.checkSimCertV3_sound",
        "ProofOven.Kernel.CoreV3Sim.checkSimCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound",
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound_with_ideal_half",
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_bit_guess_sound",
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Correct.checkProof_sound",
        "ProofOven.Kernel.CoreV3Correct.checkProof",
    ),
    (
        "ProofOven.Kernel.CoreV3Correct.checkProof_sound_nonEmpty",
        "ProofOven.Kernel.CoreV3Correct.checkProof",
    ),
    (
        "ProofOven.Kernel.hop_chain_bound_sound",
        "ProofOven.Kernel.checkHopChain",
    ),
    (
        "ProofOven.Kernel.hop_chain_reduction_sound",
        "ProofOven.Kernel.checkHopChain",
    ),
    (
        "ProofOven.Kernel.hop_chain_crypto_expr_sound",
        "ProofOven.Kernel.checkHopChain",
    ),
    (
        "ProofOven.Kernel.checkCryptoExprHopChain_sound",
        "ProofOven.Kernel.checkCryptoExprHopChain",
    ),
    (
        "ProofOven.Metatheory.GameIrSoundness.checkHopChainV2_sound",
        "ProofOven.Kernel.checkHopChainV2",
    ),
    (
        "ProofOven.Kernel.Lrat.checkLrat_sound",
        "ProofOven.Kernel.Lrat.checkLrat",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps_sound",
        "ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.matchPat_sound",
        "ProofOven.Kernel.CryptoExpr.matchPat",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.applyRuleRoot_sound",
        "ProofOven.Kernel.CryptoExpr.applyRuleRoot",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.applyRuleAt_sound",
        "ProofOven.Kernel.CryptoExpr.applyRuleAt",
    ),
    (
        "ProofOven.Kernel.TreeForking.checkTreeForkingClaim_sound",
        "ProofOven.Kernel.TreeForking.checkTreeForkingClaim",
    ),
];

/// Pinned standalone metatheory and non-vacuity witness theorems that must exist as genuine
/// non-trivial `.thmInfo`s in the kernel-replayed `Environment`.
pub(crate) const PINNED_STANDALONE_SOUNDNESS_THEOREMS: &[&str] = &[
    "ProofOven.Kernel.CryptoExpr.guardedCanonicalTableValid_non_trivial",
    "ProofOven.Metatheory.GameIrSoundness.program_equiv_sound",
    "ProofOven.Metatheory.GameIrSoundness.reduction_v2_sound",
    "ProofOven.Metatheory.GameIrSoundness.hybrid_lift_v2_sound",
    "ProofOven.Metatheory.GameIrSoundness.statistical_v2_sound",
    "ProofOven.Metatheory.GameIrSoundness.identical_until_bad_non_vacuous",
    "ProofOven.Kernel.AsyncUC.broken_secret_leak_not_uc_realizes",
];

pub(crate) fn escape_lean_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub(crate) fn lean_name_expr(dotted: &str) -> String {
    let elems = dotted
        .split('.')
        .map(escape_lean_str)
        .collect::<Vec<_>>()
        .join(", ");
    format!("mkMod [{elems}]")
}

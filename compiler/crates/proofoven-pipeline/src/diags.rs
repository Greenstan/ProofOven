//! Pure verdict ordering, diagnostic deduplication, horizon reconciliation,
//! and level-enforced lowering helpers shared by CLI and WASM.

use proofoven_cryptanalysis::witness::{
    ATTACK_FOUND_VERDICT_LABEL, INCONCLUSIVE_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL,
};
use proofoven_cryptanalysis::{AttackWitness, EpistemicHorizonReceipt};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::{Level, SourceFile};
use std::collections::BTreeSet;

pub const FINDINGS_DETECTED_VERDICT_LABEL: &str = "FINDINGS DETECTED WITHIN MODEL";

/// Strict severity ordering across `OvenVerdict` values (higher = worse).
pub fn verdict_priority(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::NoClaims => 2,
        OvenVerdict::ParBaked => 3,
        OvenVerdict::BurntWeak => 4,
        OvenVerdict::Underbaked => 5,
        OvenVerdict::Burnt => 6,
        OvenVerdict::Raw => 7,
    }
}

/// Return the worse (higher-priority) of two `OvenVerdict` values.
pub fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_priority(b) > verdict_priority(a) {
        b
    } else {
        a
    }
}

/// Single invariant for `exit_code == 0` / `ok: true`: no `Severity::Error`
/// diagnostic may coexist with a passing verdict (`Baked`/`Proofed`/`NoClaims`/`ParBaked`).
pub fn fold_error_verdict(verdict: OvenVerdict, diags: &[DiagnosticEnvelope]) -> OvenVerdict {
    let mut out = verdict;
    for d in diags {
        if d.severity == Severity::Error {
            let impact = match d.verdict_impact {
                OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked => OvenVerdict::Underbaked,
                other => other,
            };
            out = combine_verdict(out, impact);
        }
    }
    out
}

/// Remove raw `Severity::Error` diagnostics belonging to witnesses that were
/// demoted to unclaimed/out-of-scope warnings.
pub fn strip_witness_error_diags(diags: &mut Vec<DiagnosticEnvelope>, witnesses: &[AttackWitness]) {
    if witnesses.is_empty() {
        return;
    }
    diags.retain(|d| {
        if d.severity != Severity::Error {
            return true;
        }
        !witnesses.iter().any(|dw| {
            d.code == dw.diagnostic.code
                && d.message == dw.diagnostic.message
                && d.witness_artifact == dw.diagnostic.witness_artifact
        })
    });
}

/// Deduplicate diagnostics deterministically by `(code, start, end, message)`.
pub fn dedup_diagnostics(diags: Vec<DiagnosticEnvelope>) -> Vec<DiagnosticEnvelope> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for d in diags {
        let key = (
            d.code.clone(),
            d.primary_span.start,
            d.primary_span.end,
            d.message.clone(),
        );
        if seen.insert(key) {
            out.push(d);
        }
    }
    out
}

/// Reconcile an `EpistemicHorizonReceipt::verdict_label` with the final verdict,
/// inconclusive status, and findings status so it never claims
/// `NO ATTACK FOUND WITHIN MODEL` alongside `Burnt` / findings / inconclusive exits.
pub fn reconcile_horizon_label(
    horizon: &mut EpistemicHorizonReceipt,
    final_verdict: OvenVerdict,
    has_inconclusive: bool,
    has_findings: bool,
) {
    let findings_present = has_findings
        || matches!(
            final_verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Raw
        );
    if findings_present {
        if horizon.verdict_label == NO_ATTACK_VERDICT_LABEL
            || horizon.verdict_label == INCONCLUSIVE_VERDICT_LABEL
        {
            horizon.verdict_label = FINDINGS_DETECTED_VERDICT_LABEL.to_string();
        }
    } else if has_inconclusive {
        horizon.verdict_label = INCONCLUSIVE_VERDICT_LABEL.to_string();
    } else if horizon.verdict_label == INCONCLUSIVE_VERDICT_LABEL
        || horizon.verdict_label == ATTACK_FOUND_VERDICT_LABEL
        || horizon.verdict_label == FINDINGS_DETECTED_VERDICT_LABEL
    {
        horizon.verdict_label = NO_ATTACK_VERDICT_LABEL.to_string();
    }
}

/// Lower and statically check an `.oven` AST while applying Spec 15 F6 level enforcement:
/// a requested/kitchen level can raise but never lower a file's declared level.
pub fn lower_and_check_with_level(
    ast: SourceFile,
    requested_level: Option<Level>,
) -> proofoven_ir::CompileResult {
    let mut ir = proofoven_ir::lower::lower_ast(ast);
    if let Some(req) = requested_level
        && req > ir.level
    {
        ir.level = req;
    }

    let mut diagnostics = Vec::new();
    diagnostics.extend(proofoven_ir::typecheck::check_types(&ir));
    diagnostics.extend(proofoven_ir::adequacy::check_adequacy(&ir));
    let (estimates, bigo_diags) = proofoven_ir::bigo::analyze_bigo_with_diagnostics(&ir);
    ir.bigo_estimates = estimates;
    diagnostics.extend(bigo_diags);

    proofoven_ir::CompileResult { ir, diagnostics }
}

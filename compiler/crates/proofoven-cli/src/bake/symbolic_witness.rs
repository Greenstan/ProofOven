use proofoven_cryptanalysis::{AccessModel, AttackGoal, AttackWitness};
use proofoven_cryptanalysis::symbolic_msr::{MsrVerdict, SymbolicProtocolReport};
use proofoven_engines::{EngineVerdictKind, SymbolicFragment};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_syntax::Span;
use super::symbolic::{SymbolicEnginePassOutput, symbolic_result_has_security_header};

pub(super) fn symbolic_results_to_witnesses(
    pass: &SymbolicEnginePassOutput,
    ir: Option<&TypedIr>,
    sym_explicit: bool,
) -> (Vec<AttackWitness>, Vec<DiagnosticEnvelope>) {
    let mut witnesses = Vec::new();
    let mut diags = Vec::new();
    for (idx, res) in pass.results.iter().enumerate() {
        match res.verdict {
            EngineVerdictKind::Burnt => {
                for rv in res
                    .replay_verifications
                    .iter()
                    .filter(|r| r.reexecuted_verified)
                {
                    let attack_id =
                        format!("SYM-{}-{}", rv.engine.to_ascii_uppercase(), rv.property);
                    let summary = format!(
                        "Symbolic attack verified by {} and independently replayed on `{}` (property `{}`){}.",
                        rv.engine,
                        res.protocol_name,
                        rv.property,
                        rv.derived_term
                            .as_deref()
                            .map(|t| format!(": derived `{t}`"))
                            .unwrap_or_default()
                    );
                    let diag = DiagnosticEnvelope::error(
                        "E_CA_ATTACK_VERIFIED",
                        OvenVerdict::Burnt,
                        Span::default(),
                        summary.clone(),
                    )
                    .with_cause(BurnCause::AttackWitness)
                    .with_repair("Inspect the symbolic attack trace and strengthen peer authentication, freshness, or nonce uniqueness.");
                    diags.push(diag.clone());
                    witnesses.push(AttackWitness {
                        attack_id,
                        attack_class: "SymbolicProtocolAttack".to_string(),
                        target_name: res.protocol_name.clone(),
                        summary,
                        reexecuted_verified: true,
                        trace_steps: rv.replay_steps.clone(),
                        recovered_secret: rv.derived_term.clone(),
                        observed_advantage: Some(1.0),
                        claimed_bound: Some(0.0),
                        goal: Some(if rv.derived_term.is_some() {
                            AttackGoal::MessageRecovery
                        } else {
                            AttackGoal::Forgery
                        }),
                        access_model: Some(AccessModel::ActiveProtocol),
                        queries: None,
                        data_bytes: None,
                        repair_recipe: vec![
                            "Ensure peer identity binding, freshness nonces/timestamps, and unique AEAD nonces.".to_string(),
                        ],
                        diagnostic: diag,
                    });
                }
            }
            EngineVerdictKind::EngineDisagreement => {
                let bundle = res
                    .bug_bundle_dir
                    .as_ref()
                    .map(|p| format!(" (bug bundle: {})", p.display()))
                    .unwrap_or_default();
                diags.push(DiagnosticEnvelope::error(
                    "E_ENGINE_DISAGREEMENT",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "ENGINE-DISAGREEMENT on protocol `{}`: reference engines produced conflicting definite verdicts{bundle}",
                        res.protocol_name
                    ),
                ));
            }
            EngineVerdictKind::ReplayFailed => {
                let bundle = res
                    .bug_bundle_dir
                    .as_ref()
                    .map(|p| format!(" (bug bundle: {})", p.display()))
                    .unwrap_or_default();
                diags.push(DiagnosticEnvelope::error(
                    "E_ENGINE_REPLAY_FAILED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "REPLAY-FAILED on protocol `{}`: candidate symbolic attack failed independent Dolev-Yao replay{bundle}",
                        res.protocol_name
                    ),
                ));
            }
            EngineVerdictKind::EngineUnavailable => {
                let requires_external =
                    sym_explicit || !matches!(res.fragment, SymbolicFragment::Unsupported(_));
                if requires_external {
                    diags.push(DiagnosticEnvelope::error(
                        "E_ENGINE_UNAVAILABLE",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "ENGINE-UNAVAILABLE on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                } else {
                    diags.push(DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "ENGINE-UNAVAILABLE on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                }
            }
            EngineVerdictKind::ModelIllformed => {
                if sym_explicit {
                    diags.push(DiagnosticEnvelope::error(
                        "E_SYN_UNEXPECTED_TOKEN",
                        OvenVerdict::Raw,
                        Span::default(),
                        format!(
                            "MODEL-ILLFORMED in symbolic engine on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                } else {
                    diags.push(DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "MODEL-ILLFORMED in symbolic engine on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                }
            }
            EngineVerdictKind::Unknown => {
                let has_sec_hdr = ir.is_some_and(|typed| {
                    symbolic_result_has_security_header(pass, idx, typed, &res.protocol_name)
                });
                let is_lowering_failure = res
                    .notes
                    .iter()
                    .any(|n| n.starts_with("symbolic lowering failed:"));
                if sym_explicit || has_sec_hdr || is_lowering_failure {
                    let mut reasons: Vec<String> = res.notes.clone();
                    if res.tamarin_report.as_ref().is_some_and(|t| t.timed_out) {
                        reasons.push("tamarin timed out".to_string());
                    }
                    if res.proverif_report.as_ref().is_some_and(|p| p.timed_out) {
                        reasons.push("proverif timed out".to_string());
                    }
                    let detail = if reasons.is_empty() {
                        "symbolic engine returned Unknown / analysis incomplete".to_string()
                    } else {
                        reasons.join("; ")
                    };
                    let mut d = DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "[{}] Symbolic engine returned UNKNOWN (INCONCLUSIVE) on protocol `{}`: {detail}",
                            res.protocol_name, res.protocol_name
                        ),
                    );
                    d.verdict_impact = OvenVerdict::Underbaked;
                    diags.push(d);
                }
            }
            EngineVerdictKind::Proved => {}
        }
    }

    // Opus:RT-6-7, DS:EXT-GW5-51, Kimi:RT-1-12: Fold every `native_reports` entry
    // produced under `--engine native` into concrete witnesses/diagnostics so
    // `AttackFound` exits 5 (BURNT), `BudgetExhausted` exits 2 (INCONCLUSIVE in
    // attack / Underbaked in bake), and `Verified` stays explicitly `[EXPERIMENTAL]`.
    fn push_native_attack(
        witnesses: &mut Vec<AttackWitness>,
        diags: &mut Vec<DiagnosticEnvelope>,
        nr: &SymbolicProtocolReport,
        steps: &[proofoven_cryptanalysis::symbolic_msr::MsrTraceStep],
        property_violated: &str,
        attacker_knowledge_witness: &Option<proofoven_cryptanalysis::symbolic_msr::Term>,
    ) {
        let attack_id = format!("SYM-NATIVE-MSR-{property_violated}");
        let derived_term = attacker_knowledge_witness.as_ref().map(ToString::to_string);
        let summary = format!(
            "[EXPERIMENTAL-NATIVE-MSR] Symbolic attack found by `{}` on `{}` (property `{}`){}.",
            nr.engine_id,
            nr.protocol_name,
            property_violated,
            derived_term
                .as_deref()
                .map(|t| format!(": derived `{t}`"))
                .unwrap_or_default()
        );
        let trace_steps: Vec<String> = steps
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let acts = if s.actions.is_empty() {
                    String::new()
                } else {
                    format!(
                        " [{}]",
                        s.actions
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                format!("{}. {}{}", i + 1, s.rule_name, acts)
            })
            .collect();
        let diag = DiagnosticEnvelope::error(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            Span::default(),
            summary.clone(),
        )
        .with_cause(BurnCause::AttackWitness)
        .with_repair(
            "Inspect the [EXPERIMENTAL-NATIVE-MSR] attack trace and confirm with Tamarin/ProVerif (`--engine both`).",
        );
        diags.push(diag.clone());
        witnesses.push(AttackWitness {
            attack_id,
            attack_class: "SymbolicProtocolAttack".to_string(),
            target_name: nr.protocol_name.clone(),
            summary,
            // Native MSR traces are not independently replayed (unlike Tamarin/ProVerif replay_verifications).
            reexecuted_verified: false,
            trace_steps,
            recovered_secret: derived_term.clone(),
            observed_advantage: Some(1.0),
            claimed_bound: Some(0.0),
            goal: Some(if derived_term.is_some() {
                AttackGoal::MessageRecovery
            } else {
                AttackGoal::Forgery
            }),
            access_model: Some(AccessModel::ActiveProtocol),
            queries: None,
            data_bytes: None,
            repair_recipe: vec![
                "Inspect the [EXPERIMENTAL-NATIVE-MSR] attack trace and strengthen peer authentication, freshness, or secret protection.".to_string(),
            ],
            diagnostic: diag,
        });
    }

    for nr in &pass.native_reports {
        let mut has_prop_attack = false;
        let mut has_prop_budget_exhausted = false;
        let overall_is_budget_exhausted =
            matches!(&nr.overall_verdict, MsrVerdict::BudgetExhausted { .. });

        for (prop_name, verdict) in &nr.property_results {
            match verdict {
                MsrVerdict::AttackFound {
                    steps,
                    property_violated,
                    attacker_knowledge_witness,
                } => {
                    has_prop_attack = true;
                    push_native_attack(
                        &mut witnesses,
                        &mut diags,
                        nr,
                        steps,
                        property_violated,
                        attacker_knowledge_witness,
                    );
                }
                MsrVerdict::BudgetExhausted {
                    states_explored,
                    reason,
                } => {
                    has_prop_budget_exhausted = true;
                    if !overall_is_budget_exhausted {
                        let mut d = DiagnosticEnvelope::warning(
                            "W_ATTACK_INCONCLUSIVE",
                            Span::default(),
                            format!(
                                "[{}] [EXPERIMENTAL-NATIVE-MSR] Native bounded MSR engine returned BudgetExhausted (INCONCLUSIVE) on protocol `{}` property `{}` after {} state(s): {reason}",
                                nr.protocol_name, nr.protocol_name, prop_name, states_explored
                            ),
                        );
                        d.verdict_impact = OvenVerdict::Underbaked;
                        diags.push(d);
                    }
                }
                MsrVerdict::Verified { .. } => {}
            }
        }

        match &nr.overall_verdict {
            MsrVerdict::AttackFound {
                steps,
                property_violated,
                attacker_knowledge_witness,
            } => {
                if !has_prop_attack {
                    push_native_attack(
                        &mut witnesses,
                        &mut diags,
                        nr,
                        steps,
                        property_violated,
                        attacker_knowledge_witness,
                    );
                }
            }
            MsrVerdict::BudgetExhausted {
                states_explored,
                reason,
            } => {
                let mut d = DiagnosticEnvelope::warning(
                    "W_ATTACK_INCONCLUSIVE",
                    Span::default(),
                    format!(
                        "[{}] [EXPERIMENTAL-NATIVE-MSR] Native bounded MSR engine returned BudgetExhausted (INCONCLUSIVE) on protocol `{}` after {} state(s): {reason}",
                        nr.protocol_name, nr.protocol_name, states_explored
                    ),
                );
                d.verdict_impact = OvenVerdict::Underbaked;
                diags.push(d);
            }
            MsrVerdict::Verified {
                states_explored,
                max_depth_reached,
            } => {
                if !has_prop_attack && !has_prop_budget_exhausted {
                    let mut note = DiagnosticEnvelope::warning(
                        "N_NATIVE_MSR_EXPERIMENTAL_VERIFIED",
                        Span::default(),
                        format!(
                            "[{}] [EXPERIMENTAL] Native bounded MSR engine ({}, trust={}) found no violation for `{}` within {} state(s) and max_depth={}; this is NOT a Tamarin/ProVerif proof.",
                            nr.protocol_name,
                            nr.engine_id,
                            nr.trust_level,
                            nr.protocol_name,
                            states_explored,
                            max_depth_reached
                        ),
                    );
                    note.severity = Severity::Note;
                    diags.push(note);
                }
            }
        }
    }
    (witnesses, diags)
}

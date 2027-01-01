use super::diff::replay_diff_divergence;
use super::sim::{run_schedules, ScheduleOutcome};
use super::state::{build_attack_schedules, ReplayGoal};
use super::terms::MAX_DFS_NODES;
use crate::ir_model::{sanitize_ident, SecurityObligation, SymbolicProtocolModel};
use crate::status::{ParsedAttackWitness, WitnessKind};
use serde::{Deserialize, Serialize};

/// Result of independently replaying a single candidate attack witness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayVerification {
    pub engine: String,
    pub property: String,
    pub reexecuted_verified: bool,
    pub replay_steps: Vec<String>,
    pub derived_term: Option<String>,
    pub failure_reason: Option<String>,
}

/// Independently verify a candidate symbolic attack witness against `model`.
pub fn replay_symbolic_attack(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
) -> ReplayVerification {
    let fail = |steps: Vec<String>, reason: String| ReplayVerification {
        engine: witness.engine.clone(),
        property: witness.property.clone(),
        reexecuted_verified: false,
        replay_steps: steps,
        derived_term: None,
        failure_reason: Some(reason),
    };

    // Guard 1: Reject empty/missing trace lines (RT-W5-05).
    if witness.trace_lines.is_empty() {
        return fail(
            Vec::new(),
            "rejected witness with empty trace_lines".to_string(),
        );
    }

    // Guard 2: Exact obligation ID match (never substring `.contains()`).
    let Some(ob) = find_obligation(model, witness) else {
        return fail(
            Vec::new(),
            format!(
                "forged or unknown property `{}` does not match any obligation in `{}`",
                witness.property, model.name
            ),
        );
    };

    // Guard 3: Witness kind must match obligation class (RT-W5-05).
    if !witness_kind_matches(ob, &witness.kind) {
        return fail(
            Vec::new(),
            format!(
                "witness kind `{:?}` does not match obligation `{}`",
                witness.kind,
                ob.id()
            ),
        );
    }

    match ob {
        SecurityObligation::KeystreamUnique {
            role,
            key_var,
            nonce_var,
            ..
        } => replay_keystream_unique(model, witness, role, key_var, nonce_var),
        SecurityObligation::Secrecy {
            role, var, ..
        } => replay_secrecy_violation(model, witness, role, var),
        SecurityObligation::InjectiveAgreement {
            commit_role,
            running_role,
            agree_vars,
            running_agree_vars,
            ..
        } => {
            let run_vars = if running_agree_vars.is_empty() {
                agree_vars.as_slice()
            } else {
                running_agree_vars.as_slice()
            };
            replay_agreement_violation(model, witness, commit_role, running_role, agree_vars, run_vars)
        }
        SecurityObligation::DiffEquiv { .. } => replay_diff_divergence(model, witness),
    }
}

fn witness_kind_matches(ob: &SecurityObligation, kind: &WitnessKind) -> bool {
    match ob {
        SecurityObligation::Secrecy { .. } => matches!(kind, WitnessKind::Secrecy { .. }),
        SecurityObligation::InjectiveAgreement { .. } => {
            matches!(kind, WitnessKind::Agreement { .. })
        }
        SecurityObligation::KeystreamUnique { .. } => {
            matches!(kind, WitnessKind::KeystreamReuse { .. })
        }
        SecurityObligation::DiffEquiv { .. } => {
            matches!(kind, WitnessKind::EquivalenceDivergence)
        }
    }
}

/// Exact obligation matcher (zero substring `.contains()` on obligation IDs).
fn find_obligation<'a>(
    model: &'a SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
) -> Option<&'a SecurityObligation> {
    // 1. Exact ID match (Tamarin lemma names & direct obligation IDs).
    if let Some(ob) = model.obligations.iter().find(|o| o.id() == witness.property) {
        return Some(ob);
    }

    // 2. Exact ProVerif query-form matches.
    if witness.property == "Observational equivalence" {
        return model
            .obligations
            .iter()
            .find(|o| matches!(o, SecurityObligation::DiffEquiv { .. }));
    }

    if let Some(sec_ev) = extract_pv_secrecy_event(&witness.property) {
        for ob in &model.obligations {
            if let SecurityObligation::Secrecy { id, .. } = ob {
                if let Ok(safe) = sanitize_ident(id) {
                    if sec_ev == format!("Secret_{safe}") {
                        return Some(ob);
                    }
                }
            }
        }
        return None;
    }

    if let Some((commit_ev, run_ev)) = extract_pv_agreement_events(&witness.property) {
        for ob in &model.obligations {
            if let SecurityObligation::InjectiveAgreement {
                commit_role,
                running_role,
                ..
            } = ob
            {
                if let (Ok(sc), Ok(sr)) = (sanitize_ident(commit_role), sanitize_ident(running_role))
                {
                    if commit_ev == format!("Commit_{sc}") && run_ev == format!("Running_{sr}") {
                        return Some(ob);
                    }
                }
            }
        }
        return None;
    }

    None
}

fn extract_pv_secrecy_event(prop: &str) -> Option<&str> {
    let s = prop.trim();
    let s = s.strip_prefix("not ").unwrap_or(s).trim();
    let rest = s.strip_prefix("event(")?;
    let end = rest.find(|c: char| c == '(' || c == ')')?;
    let ev_name = &rest[..end];
    if ev_name.is_empty() {
        return None;
    }
    let after_ev = &rest[end..];
    if after_ev.contains("&& attacker(") {
        Some(ev_name)
    } else {
        None
    }
}

fn extract_pv_agreement_events(prop: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = prop.trim().split_once("==>")?;
    let l_rest = lhs.trim().strip_prefix("inj-event(")?;
    let l_end = l_rest.find(|c: char| c == '(' || c == ')')?;
    let commit_ev = &l_rest[..l_end];

    let r_rest = rhs.trim().strip_prefix("inj-event(")?;
    let r_end = r_rest.find(|c: char| c == '(' || c == ')')?;
    let run_ev = &r_rest[..r_end];

    if commit_ev.is_empty() || run_ev.is_empty() {
        None
    } else {
        Some((commit_ev, run_ev))
    }
}

fn replay_keystream_unique(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
    _target_role: &str,
    _key_var: &str,
    _nonce_var: &str,
) -> ReplayVerification {
    let schedules = build_attack_schedules(model);
    match run_schedules(model, schedules, &ReplayGoal::KeystreamUnique) {
        ScheduleOutcome::Found(derived, steps) => ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: true,
            replay_steps: steps,
            derived_term: Some(derived),
            failure_reason: None,
        },
        ScheduleOutcome::NotFound { budget_exhausted } => {
            let reason = if budget_exhausted {
                format!(
                    "replay DFS budget exhausted ({MAX_DFS_NODES} nodes/schedule); no (key, nonce) keystream reuse observed during concrete replay"
                )
            } else {
                "no (key, nonce) keystream reuse observed during concrete replay".to_string()
            };
            ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            }
        }
    }
}

fn replay_secrecy_violation(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
    target_role: &str,
    target_var: &str,
) -> ReplayVerification {
    let goal = ReplayGoal::Secrecy {
        target_role,
        target_var,
    };
    let schedules = build_attack_schedules(model);
    match run_schedules(model, schedules, &goal) {
        ScheduleOutcome::Found(derived, steps) => ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: true,
            replay_steps: steps,
            derived_term: Some(derived),
            failure_reason: None,
        },
        ScheduleOutcome::NotFound { budget_exhausted } => {
            let reason = if budget_exhausted {
                format!(
                    "replay DFS budget exhausted ({MAX_DFS_NODES} nodes/schedule); concrete Dolev-Yao replay could not derive `{target_var}` for honest `{target_role}` in `{}`",
                    model.name
                )
            } else {
                format!(
                    "concrete Dolev-Yao replay could not derive `{target_var}` for honest `{target_role}` in `{}`",
                    model.name
                )
            };
            ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            }
        }
    }
}

fn replay_agreement_violation(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
    commit_role: &str,
    running_role: &str,
    commit_vars: &[String],
    run_vars: &[String],
) -> ReplayVerification {
    let goal = ReplayGoal::InjectiveAgreement {
        commit_role,
        running_role,
        commit_vars,
        run_vars,
    };
    let schedules = build_attack_schedules(model);
    match run_schedules(model, schedules, &goal) {
        ScheduleOutcome::Found(derived, steps) => ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: true,
            replay_steps: steps,
            derived_term: Some(derived),
            failure_reason: None,
        },
        ScheduleOutcome::NotFound { budget_exhausted } => {
            let reason = if budget_exhausted {
                format!(
                    "replay DFS budget exhausted ({MAX_DFS_NODES} nodes/schedule); concrete Dolev-Yao replay did not find an injective agreement violation ({commit_role} -> {running_role}) in `{}`",
                    model.name
                )
            } else {
                format!(
                    "concrete Dolev-Yao replay did not find an injective agreement violation ({commit_role} -> {running_role}) in `{}`",
                    model.name
                )
            };
            ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            }
        }
    }
}

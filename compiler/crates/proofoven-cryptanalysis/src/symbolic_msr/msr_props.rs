use std::collections::BTreeSet;

use super::intruder::attacker_can_derive_tracked;
use super::msr_engine::MsrState;
use super::msr_types::{MsrFact, TraceProperty};
use super::term::Term;

/// Evaluate all trace properties on a reachable MSR state.
/// Returns `Some((property_label, optional_leaked_term))` on the first violation.
pub(super) fn check_properties(
    state: &MsrState,
    properties: &[TraceProperty],
    deriv_truncated: &mut Option<String>,
) -> Option<(String, Option<Term>)> {
    for prop in properties {
        match prop {
            TraceProperty::Secrecy {
                label,
                allow_compromise_before_heal,
            } => {
                let mut compromised = false;
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == "Compromise" {
                            compromised = true;
                        } else if name == "Heal" {
                            compromised = false;
                        } else if name == label {
                            if *allow_compromise_before_heal && compromised {
                                continue;
                            }
                            if let Some(secret) = args.first() {
                                let mut dt = false;
                                if attacker_can_derive_tracked(&state.knowledge, secret, &mut dt) {
                                    return Some((prop.label(), Some(secret.clone())));
                                }
                                if dt {
                                    deriv_truncated.get_or_insert_with(|| {
                                        format!(
                                            "attacker derivation fuel cap (12) reached while checking {} on {}",
                                            prop.label(),
                                            secret
                                        )
                                    });
                                }
                            }
                        }
                    }
                }
            }
            TraceProperty::InjectiveAgreement {
                commit_event,
                running_event,
            } => {
                // Track available (unmatched) running events before each commit event.
                let mut available_running: Vec<Vec<Term>> = Vec::new();
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == running_event {
                            available_running.push(args.clone());
                        } else if name == commit_event {
                            let matched_pos = available_running
                                .iter()
                                .position(|r_args| agreement_args_match(args, r_args));
                            if let Some(pos) = matched_pos {
                                available_running.remove(pos);
                            } else {
                                return Some((
                                    prop.label(),
                                    args.last().cloned(),
                                ));
                            }
                        }
                    }
                }
            }
            TraceProperty::ForwardSecrecy {
                secret_event,
                compromise_event,
            } => {
                let mut compromised_yet = false;
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == compromise_event {
                            compromised_yet = true;
                        } else if name == secret_event && !compromised_yet {
                            if let Some(secret) = args.first() {
                                let mut dt = false;
                                if attacker_can_derive_tracked(&state.knowledge, secret, &mut dt) {
                                    return Some((prop.label(), Some(secret.clone())));
                                }
                                if dt {
                                    deriv_truncated.get_or_insert_with(|| {
                                        format!(
                                            "attacker derivation fuel cap (12) reached while checking {} on {}",
                                            prop.label(),
                                            secret
                                        )
                                    });
                                }
                            }
                        }
                    }
                }
            }
            TraceProperty::PostCompromiseSecurity {
                secret_event,
                compromise_event,
                heal_event,
            } => {
                let mut saw_compromise = false;
                let mut healed_after_compromise = false;
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == compromise_event {
                            saw_compromise = true;
                            healed_after_compromise = false;
                        } else if name == heal_event && saw_compromise {
                            healed_after_compromise = true;
                        } else if name == secret_event && healed_after_compromise {
                            if let Some(secret) = args.first() {
                                let mut dt = false;
                                if attacker_can_derive_tracked(&state.knowledge, secret, &mut dt) {
                                    return Some((prop.label(), Some(secret.clone())));
                                }
                                if dt {
                                    deriv_truncated.get_or_insert_with(|| {
                                        format!(
                                            "attacker derivation fuel cap (12) reached while checking {} on {}",
                                            prop.label(),
                                            secret
                                        )
                                    });
                                }
                            }
                        }
                    }
                }
            }
            TraceProperty::RevocationEnforced {
                revoke_event,
                decrypt_event,
            } => {
                let mut revoked: BTreeSet<Term> = BTreeSet::new();
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == revoke_event {
                            if let Some(party) = args.first() {
                                revoked.insert(party.clone());
                            }
                        } else if name == decrypt_event {
                            if let Some(party) = args.first() {
                                if revoked.contains(party) {
                                    return Some((
                                        prop.label(),
                                        args.get(1).cloned().or_else(|| Some(party.clone())),
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// Match `Commit(a, b, rest...)` against `Running(b, a, rest...)` (standard Lowe/Tamarin
/// swapped-partner convention); for arity < 2, exact match.
fn agreement_args_match(commit_args: &[Term], running_args: &[Term]) -> bool {
    if commit_args.len() != running_args.len() {
        return false;
    }
    if commit_args.len() < 2 {
        return commit_args == running_args;
    }
    commit_args[0] == running_args[1]
        && commit_args[1] == running_args[0]
        && commit_args[2..] == running_args[2..]
}

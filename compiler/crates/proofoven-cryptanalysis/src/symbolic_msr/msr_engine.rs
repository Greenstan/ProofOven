use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::intruder::close_intruder_knowledge_bounded;
use super::msr_match::{find_rule_firings_tracked, find_rule_firings_tracked_with_synth};
use super::msr_props::check_properties;
use super::msr_synth::{
    build_intruder_synth_pools, collect_public_atoms_initial, collect_public_atoms_rule,
};
use super::msr_types::{
    MsrBudget, MsrFact, MsrInitialState, MsrRule, MsrTraceStep, MsrVerdict, TraceProperty,
};
use super::term::Term;

#[derive(Debug, Clone)]
pub(super) struct MsrState {
    pub(super) linear_facts: BTreeMap<MsrFact, usize>,
    pub(super) persist_facts: BTreeSet<MsrFact>,
    pub(super) knowledge: BTreeSet<Term>,
    pub(super) actions: Vec<MsrFact>,
    pub(super) trace: Vec<MsrTraceStep>,
    pub(super) rule_counts: BTreeMap<String, u32>,
}

impl MsrState {
    fn fingerprint(&self, properties: &[TraceProperty]) -> StateFingerprint {
        let mut relevant_events: BTreeSet<&str> = BTreeSet::new();
        let mut order_sensitive = false;
        for prop in properties {
            match prop {
                TraceProperty::Secrecy { label, .. } => {
                    relevant_events.insert(label.as_str());
                    relevant_events.insert("Compromise");
                    relevant_events.insert("Heal");
                }
                TraceProperty::InjectiveAgreement {
                    commit_event,
                    running_event,
                } => {
                    relevant_events.insert(commit_event.as_str());
                    relevant_events.insert(running_event.as_str());
                    order_sensitive = true;
                }
                TraceProperty::ForwardSecrecy {
                    secret_event,
                    compromise_event,
                } => {
                    relevant_events.insert(secret_event.as_str());
                    relevant_events.insert(compromise_event.as_str());
                    order_sensitive = true;
                }
                TraceProperty::PostCompromiseSecurity {
                    secret_event,
                    compromise_event,
                    heal_event,
                } => {
                    relevant_events.insert(secret_event.as_str());
                    relevant_events.insert(compromise_event.as_str());
                    relevant_events.insert(heal_event.as_str());
                    order_sensitive = true;
                }
                TraceProperty::RevocationEnforced {
                    revoke_event,
                    decrypt_event,
                } => {
                    relevant_events.insert(revoke_event.as_str());
                    relevant_events.insert(decrypt_event.as_str());
                    order_sensitive = true;
                }
            }
        }
        let action_summary: Vec<MsrFact> = if order_sensitive {
            self.actions
                .iter()
                .filter(|a| matches!(a, MsrFact::Action(n, _) if relevant_events.contains(n.as_str())))
                .cloned()
                .collect()
        } else {
            let set: BTreeSet<MsrFact> = self
                .actions
                .iter()
                .filter(|a| matches!(a, MsrFact::Action(n, _) if relevant_events.contains(n.as_str())))
                .cloned()
                .collect();
            set.into_iter().collect()
        };

        StateFingerprint {
            linear_facts: self.linear_facts.clone(),
            persist_facts: self.persist_facts.clone(),
            knowledge: self.knowledge.clone(),
            action_summary,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct StateFingerprint {
    linear_facts: BTreeMap<MsrFact, usize>,
    persist_facts: BTreeSet<MsrFact>,
    knowledge: BTreeSet<Term>,
    action_summary: Vec<MsrFact>,
}

/// Engine B: Verify security trace properties of a Stateful Multiset Rewriting (MSR)
/// protocol model via BFS state-space exploration with linear-fact consumption,
/// active Dolev–Yao message synthesis, and equational intruder knowledge closure.
pub fn verify_msr_protocol(
    initial: &MsrInitialState,
    rules: &[MsrRule],
    properties: &[TraceProperty],
    budget: &MsrBudget,
) -> MsrVerdict {
    let mut init_linear: BTreeMap<MsrFact, usize> = BTreeMap::new();
    for f in &initial.linear_facts {
        let nf = f.normalize();
        *init_linear.entry(nf).or_insert(0) += 1;
    }
    let mut init_persist: BTreeSet<MsrFact> = initial
        .persist_facts
        .iter()
        .map(MsrFact::normalize)
        .collect();
    let mut init_knowledge: BTreeSet<Term> = initial
        .initial_knowledge
        .iter()
        .map(Term::normalize)
        .collect();

    // Collect public constants mentioned in rules/initial state so the intruder knows them.
    let uses_dh = rules.iter().any(rule_uses_dh)
        || initial.initial_knowledge.iter().any(term_uses_dh);
    collect_public_atoms_initial(initial, &mut init_knowledge);
    for r in rules {
        collect_public_atoms_rule(r, &mut init_knowledge);
    }
    // Always provide the intruder with an active attacker identity/value and DH exponent if needed.
    if uses_dh {
        init_knowledge.insert(Term::generator());
        init_knowledge.insert(Term::pub_const("att_e"));
    }
    let mut truncated = false;
    let mut truncation_reason: Option<String> = None;
    if let Some(reason) = close_intruder_knowledge_bounded(&mut init_knowledge, 32, 4096) {
        truncated = true;
        truncation_reason.get_or_insert(reason);
    }

    // Move any Persist facts accidentally placed in linear_facts into persist_facts
    let misplaced: Vec<MsrFact> = init_linear
        .keys()
        .filter(|f| matches!(f, MsrFact::Persist(_, _)))
        .cloned()
        .collect();
    for f in misplaced {
        init_linear.remove(&f);
        init_persist.insert(f);
    }

    let root = MsrState {
        linear_facts: init_linear,
        persist_facts: init_persist,
        knowledge: init_knowledge,
        actions: Vec::new(),
        trace: Vec::new(),
        rule_counts: BTreeMap::new(),
    };

    let mut deriv_truncated: Option<String> = None;
    if let Some((prop_name, witness)) = check_properties(&root, properties, &mut deriv_truncated) {
        return MsrVerdict::AttackFound {
            steps: Vec::new(),
            property_violated: prop_name,
            attacker_knowledge_witness: witness,
        };
    }
    if let Some(reason) = deriv_truncated.take() {
        truncated = true;
        truncation_reason.get_or_insert(reason);
    }

    let mut visited: BTreeSet<StateFingerprint> = BTreeSet::new();
    visited.insert(root.fingerprint(properties));

    let mut queue: VecDeque<MsrState> = VecDeque::new();
    queue.push_back(root);

    let mut states_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut emitted_labels: BTreeSet<String> = BTreeSet::new();

    while let Some(state) = queue.pop_front() {
        states_explored += 1;
        let depth = state.trace.len();
        if depth > max_depth_reached {
            max_depth_reached = depth;
        }
        if states_explored > budget.max_states {
            return MsrVerdict::BudgetExhausted {
                states_explored,
                reason: format!("exceeded max_states ({})", budget.max_states),
            };
        }
        if depth >= budget.max_depth {
            if !truncated {
                let (top_pool, nested_pool) = build_intruder_synth_pools(&state.knowledge, uses_dh);
                for rule in rules {
                    let mut probe_trunc = false;
                    let firings = find_rule_firings_tracked(
                        &state,
                        rule,
                        &top_pool,
                        &nested_pool,
                        1,
                        &mut probe_trunc,
                    );
                    if !firings.is_empty() || probe_trunc {
                        truncated = true;
                        truncation_reason.get_or_insert_with(|| {
                            format!(
                                "search depth cap ({}) reached with unexplored rule firings",
                                budget.max_depth
                            )
                        });
                        break;
                    }
                }
            }
            continue;
        }

        // Build candidate intruder atoms/terms for bare variable synthesis in `In(Var(_))`
        let (top_pool, nested_pool) = build_intruder_synth_pools(&state.knowledge, uses_dh);

        for rule in rules {
            let mut branch_truncated = false;
            let mut synth_depth_truncated = false;
            let firings = find_rule_firings_tracked_with_synth(
                &state,
                rule,
                &top_pool,
                &nested_pool,
                budget.max_branching_per_rule,
                &mut branch_truncated,
                &mut synth_depth_truncated,
            );
            if synth_depth_truncated {
                truncated = true;
                truncation_reason.get_or_insert_with(|| {
                    format!(
                        "rule `{}` hit synthesis depth/derivation fuel cap",
                        rule.name
                    )
                });
            }
            if branch_truncated {
                truncated = true;
                truncation_reason.get_or_insert_with(|| {
                    format!(
                        "rule `{}` exceeded max_branching_per_rule ({})",
                        rule.name, budget.max_branching_per_rule
                    )
                });
            }
            for (subst, consumed, next_linear) in firings {
                let mut next_state = MsrState {
                    linear_facts: next_linear,
                    persist_facts: state.persist_facts.clone(),
                    knowledge: state.knowledge.clone(),
                    actions: state.actions.clone(),
                    trace: state.trace.clone(),
                    rule_counts: state.rule_counts.clone(),
                };
                *next_state
                    .rule_counts
                    .entry(rule.name.clone())
                    .or_insert(0) += 1;

                let mut step_actions = Vec::with_capacity(rule.actions.len());
                for act in &rule.actions {
                    let ga = act.apply_subst(&subst);
                    if let MsrFact::Action(ref aname, _) = ga {
                        emitted_labels.insert(aname.clone());
                    }
                    next_state.actions.push(ga.clone());
                    step_actions.push(ga);
                }

                let mut produced = Vec::with_capacity(rule.conclusions.len());
                let mut knowledge_changed = false;
                for conc in &rule.conclusions {
                    let gc = conc.apply_subst(&subst);
                    produced.push(gc.clone());
                    match gc {
                        MsrFact::Linear(_, _) | MsrFact::Fr(_) => {
                            *next_state.linear_facts.entry(gc).or_insert(0) += 1;
                        }
                        MsrFact::Persist(_, _) => {
                            next_state.persist_facts.insert(gc);
                        }
                        MsrFact::Out(t) | MsrFact::K(t) => {
                            if next_state.knowledge.insert(t.normalize()) {
                                knowledge_changed = true;
                            }
                        }
                        MsrFact::Action(ref aname, _) => {
                            emitted_labels.insert(aname.clone());
                            next_state.actions.push(gc);
                        }
                        MsrFact::In(_) => {}
                    }
                }

                if knowledge_changed {
                    if let Some(reason) =
                        close_intruder_knowledge_bounded(&mut next_state.knowledge, 32, 4096)
                    {
                        truncated = true;
                        truncation_reason.get_or_insert(reason);
                    }
                }

                next_state.trace.push(MsrTraceStep {
                    rule_name: rule.name.clone(),
                    subst,
                    consumed,
                    actions: step_actions,
                    produced,
                });

                let mut step_deriv_trunc: Option<String> = None;
                if let Some((prop_name, witness)) =
                    check_properties(&next_state, properties, &mut step_deriv_trunc)
                {
                    return MsrVerdict::AttackFound {
                        steps: next_state.trace,
                        property_violated: prop_name,
                        attacker_knowledge_witness: witness,
                    };
                }
                if let Some(reason) = step_deriv_trunc {
                    truncated = true;
                    truncation_reason.get_or_insert(reason);
                }

                let fp = next_state.fingerprint(properties);
                if visited.insert(fp) {
                    queue.push_back(next_state);
                }
            }
        }
    }

    if truncated {
        return MsrVerdict::BudgetExhausted {
            states_explored,
            reason: truncation_reason
                .unwrap_or_else(|| "symbolic state-space exploration was truncated".to_string()),
        };
    }

    if properties.is_empty() {
        return MsrVerdict::BudgetExhausted {
            states_explored,
            reason: "vacuous obligation: no security properties specified".to_string(),
        };
    }
    for prop in properties {
        if let TraceProperty::Secrecy { label, .. } = prop {
            if !emitted_labels.contains(label) {
                return MsrVerdict::BudgetExhausted {
                    states_explored,
                    reason: format!(
                        "vacuous obligation: no reachable rule emitted Action({label}, ...)"
                    ),
                };
            }
        }
    }

    MsrVerdict::Verified {
        states_explored,
        max_depth_reached,
    }
}

fn rule_uses_dh(rule: &MsrRule) -> bool {
    rule.premises
        .iter()
        .chain(rule.actions.iter())
        .chain(rule.conclusions.iter())
        .any(fact_uses_dh)
}

fn fact_uses_dh(fact: &MsrFact) -> bool {
    match fact {
        MsrFact::Fr(t) | MsrFact::Out(t) | MsrFact::In(t) | MsrFact::K(t) => term_uses_dh(t),
        MsrFact::Linear(_, args) | MsrFact::Persist(_, args) | MsrFact::Action(_, args) => {
            args.iter().any(term_uses_dh)
        }
    }
}

fn term_uses_dh(term: &Term) -> bool {
    match term {
        Term::DhExp(_, _) => true,
        Term::Hash(a) => term_uses_dh(a),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::Xor(a, b) => term_uses_dh(a) || term_uses_dh(b),
        Term::Kdf(args) | Term::App(_, args) => args.iter().any(term_uses_dh),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

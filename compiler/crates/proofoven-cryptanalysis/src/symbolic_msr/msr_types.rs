use std::fmt;

use serde::{Deserialize, Serialize};

use super::term::Term;
use super::unify::{apply_subst, Subst};

/// Fact in a Tamarin-style Stateful Multiset Rewriting (MSR) protocol model.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MsrFact {
    /// Linear fresh randomness fact `Fr(t)` (consumed on firing or generated on demand).
    Fr(Term),
    /// Linear protocol state fact (strictly consumed when a rule fires).
    Linear(String, Vec<Term>),
    /// Persistent fact (e.g., long-term keys, public keys — preserved when matched).
    Persist(String, Vec<Term>),
    /// Network output fact (adds term to Dolev–Yao intruder knowledge).
    Out(Term),
    /// Network input fact (supplied/synthesized by active Dolev–Yao intruder).
    In(Term),
    /// Direct intruder knowledge fact `K(t)`.
    K(Term),
    /// Trace action label (e.g., `Secret`, `Commit`, `Running`, `Compromise`, `Heal`, `Revoke`).
    Action(String, Vec<Term>),
}

impl MsrFact {
    pub fn fr(t: Term) -> Self {
        MsrFact::Fr(t)
    }

    pub fn linear(name: impl Into<String>, args: Vec<Term>) -> Self {
        MsrFact::Linear(name.into(), args)
    }

    pub fn persist(name: impl Into<String>, args: Vec<Term>) -> Self {
        MsrFact::Persist(name.into(), args)
    }

    pub fn out(t: Term) -> Self {
        MsrFact::Out(t)
    }

    pub fn inp(t: Term) -> Self {
        MsrFact::In(t)
    }

    pub fn k(t: Term) -> Self {
        MsrFact::K(t)
    }

    pub fn action(name: impl Into<String>, args: Vec<Term>) -> Self {
        MsrFact::Action(name.into(), args)
    }

    pub fn apply_subst(&self, subst: &Subst) -> Self {
        match self {
            MsrFact::Fr(t) => MsrFact::Fr(apply_subst(t, subst)),
            MsrFact::Linear(n, args) => {
                MsrFact::Linear(n.clone(), args.iter().map(|a| apply_subst(a, subst)).collect())
            }
            MsrFact::Persist(n, args) => {
                MsrFact::Persist(n.clone(), args.iter().map(|a| apply_subst(a, subst)).collect())
            }
            MsrFact::Out(t) => MsrFact::Out(apply_subst(t, subst)),
            MsrFact::In(t) => MsrFact::In(apply_subst(t, subst)),
            MsrFact::K(t) => MsrFact::K(apply_subst(t, subst)),
            MsrFact::Action(n, args) => {
                MsrFact::Action(n.clone(), args.iter().map(|a| apply_subst(a, subst)).collect())
            }
        }
    }

    pub fn normalize(&self) -> Self {
        match self {
            MsrFact::Fr(t) => MsrFact::Fr(t.normalize()),
            MsrFact::Linear(n, args) => {
                MsrFact::Linear(n.clone(), args.iter().map(Term::normalize).collect())
            }
            MsrFact::Persist(n, args) => {
                MsrFact::Persist(n.clone(), args.iter().map(Term::normalize).collect())
            }
            MsrFact::Out(t) => MsrFact::Out(t.normalize()),
            MsrFact::In(t) => MsrFact::In(t.normalize()),
            MsrFact::K(t) => MsrFact::K(t.normalize()),
            MsrFact::Action(n, args) => {
                MsrFact::Action(n.clone(), args.iter().map(Term::normalize).collect())
            }
        }
    }
}

impl fmt::Display for MsrFact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MsrFact::Fr(t) => write!(f, "Fr({t})"),
            MsrFact::Out(t) => write!(f, "Out({t})"),
            MsrFact::In(t) => write!(f, "In({t})"),
            MsrFact::K(t) => write!(f, "K({t})"),
            MsrFact::Linear(n, args) => write_fact_args(f, n, args),
            MsrFact::Persist(n, args) => {
                write!(f, "!")?;
                write_fact_args(f, n, args)
            }
            MsrFact::Action(n, args) => write_fact_args(f, n, args),
        }
    }
}

fn write_fact_args(f: &mut fmt::Formatter<'_>, name: &str, args: &[Term]) -> fmt::Result {
    write!(f, "{name}(")?;
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{a}")?;
    }
    write!(f, ")")
}

/// Stateful multiset rewriting rule: `[premises] --[actions]-> [conclusions]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MsrRule {
    pub name: String,
    pub premises: Vec<MsrFact>,
    pub actions: Vec<MsrFact>,
    pub conclusions: Vec<MsrFact>,
}

impl MsrRule {
    pub fn new(
        name: impl Into<String>,
        premises: Vec<MsrFact>,
        actions: Vec<MsrFact>,
        conclusions: Vec<MsrFact>,
    ) -> Self {
        Self {
            name: name.into(),
            premises,
            actions,
            conclusions,
        }
    }
}

/// Security trace properties verified over MSR execution traces.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TraceProperty {
    /// Every `Action(label, [secret, ..])` must remain non-derivable by the attacker.
    /// When `allow_compromise_before_heal` is true, secrets emitted while compromised
    /// (after a `Compromise` and before a `Heal`) are excluded.
    Secrecy {
        label: String,
        allow_compromise_before_heal: bool,
    },
    /// Every `Action(commit_event, [a, b, rest..])` must match a distinct earlier
    /// `Action(running_event, [b, a, rest..])` (strict 1-to-1 injectivity).
    /// For arity < 2, matches exact argument list.
    InjectiveAgreement {
        commit_event: String,
        running_event: String,
    },
    /// Every `Action(secret_event, [secret, ..])` emitted BEFORE any `compromise_event`
    /// must remain non-derivable by the attacker even if `compromise_event` fires later.
    ForwardSecrecy {
        secret_event: String,
        compromise_event: String,
    },
    /// Every `Action(secret_event, [secret, ..])` emitted AFTER a `heal_event` that followed
    /// a `compromise_event` (with no subsequent `compromise_event`) must remain non-derivable.
    PostCompromiseSecurity {
        secret_event: String,
        compromise_event: String,
        heal_event: String,
    },
    /// After `Action(revoke_event, [party, epoch, ..])`, `Action(decrypt_event, [party, epoch, ..])`
    /// for the revoked party at that epoch (or any later event for the same party) is forbidden.
    RevocationEnforced {
        revoke_event: String,
        decrypt_event: String,
    },
}

impl TraceProperty {
    pub fn label(&self) -> String {
        match self {
            TraceProperty::Secrecy { label, .. } => format!("Secrecy({label})"),
            TraceProperty::InjectiveAgreement {
                commit_event,
                running_event,
            } => format!("InjectiveAgreement({commit_event} => {running_event})"),
            TraceProperty::ForwardSecrecy {
                secret_event,
                compromise_event,
            } => format!("ForwardSecrecy({secret_event} / {compromise_event})"),
            TraceProperty::PostCompromiseSecurity {
                secret_event,
                compromise_event,
                heal_event,
            } => format!("PostCompromiseSecurity({secret_event} / {compromise_event} -> {heal_event})"),
            TraceProperty::RevocationEnforced {
                revoke_event,
                decrypt_event,
            } => format!("RevocationEnforced({revoke_event} !> {decrypt_event})"),
        }
    }
}

/// Initial state for an MSR protocol verification run.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MsrInitialState {
    pub linear_facts: Vec<MsrFact>,
    pub persist_facts: Vec<MsrFact>,
    pub initial_knowledge: Vec<Term>,
}

/// Exploration budget for Engine B (MSR state-space search).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MsrBudget {
    pub max_states: usize,
    pub max_depth: usize,
    pub max_branching_per_rule: usize,
}

impl Default for MsrBudget {
    fn default() -> Self {
        Self {
            max_states: 5000,
            max_depth: 16,
            max_branching_per_rule: 64,
        }
    }
}

/// Single concrete step in a replayable MSR attack trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MsrTraceStep {
    pub rule_name: String,
    pub subst: Subst,
    pub consumed: Vec<MsrFact>,
    pub actions: Vec<MsrFact>,
    pub produced: Vec<MsrFact>,
}

/// Verdict returned by Engine B (Stateful Multiset Rewriting).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MsrVerdict {
    Verified {
        states_explored: usize,
        max_depth_reached: usize,
    },
    AttackFound {
        steps: Vec<MsrTraceStep>,
        property_violated: String,
        attacker_knowledge_witness: Option<Term>,
    },
    BudgetExhausted {
        states_explored: usize,
        reason: String,
    },
}

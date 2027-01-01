use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

use super::term::Term;
use super::unify::{apply_subst, match_term, unify_equational, unify_term_lists_eq, Subst};

/// Fact predicate in Horn-clause symbolic analysis.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum HornFact {
    Attacker(Term),
    Event(String, Vec<Term>),
    Msg(String, Term),
    State(String, Vec<Term>),
}

impl HornFact {
    pub fn normalize(&self) -> Self {
        match self {
            HornFact::Attacker(t) => HornFact::Attacker(t.normalize()),
            HornFact::Event(name, args) => {
                HornFact::Event(name.clone(), args.iter().map(Term::normalize).collect())
            }
            HornFact::Msg(ch, t) => HornFact::Msg(ch.clone(), t.normalize()),
            HornFact::State(name, args) => {
                HornFact::State(name.clone(), args.iter().map(Term::normalize).collect())
            }
        }
    }

    pub fn apply_subst(&self, subst: &Subst) -> Self {
        match self {
            HornFact::Attacker(t) => HornFact::Attacker(apply_subst(t, subst)),
            HornFact::Event(name, args) => HornFact::Event(
                name.clone(),
                args.iter().map(|a| apply_subst(a, subst)).collect(),
            ),
            HornFact::Msg(ch, t) => HornFact::Msg(ch.clone(), apply_subst(t, subst)),
            HornFact::State(name, args) => HornFact::State(
                name.clone(),
                args.iter().map(|a| apply_subst(a, subst)).collect(),
            ),
        }
    }

    pub fn max_depth(&self) -> usize {
        match self {
            HornFact::Attacker(t) | HornFact::Msg(_, t) => t.depth(),
            HornFact::Event(_, args) | HornFact::State(_, args) => {
                args.iter().map(Term::depth).max().unwrap_or(0)
            }
        }
    }

    pub(super) fn collect_vars_ordered(&self, out: &mut Vec<String>) {
        match self {
            HornFact::Attacker(t) | HornFact::Msg(_, t) => collect_term_vars_ordered(t, out),
            HornFact::Event(_, args) | HornFact::State(_, args) => {
                for a in args {
                    collect_term_vars_ordered(a, out);
                }
            }
        }
    }
}

impl fmt::Display for HornFact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HornFact::Attacker(t) => write!(f, "Attacker({t})"),
            HornFact::Msg(ch, t) => write!(f, "Msg({ch}, {t})"),
            HornFact::Event(name, args) | HornFact::State(name, args) => {
                let prefix = if matches!(self, HornFact::Event(_, _)) {
                    "Event"
                } else {
                    "State"
                };
                write!(f, "{prefix}:{name}(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
        }
    }
}

fn collect_term_vars_ordered(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Var(v) => {
            if !out.contains(v) {
                out.push(v.clone());
            }
        }
        Term::Fresh(_, _) | Term::Pub(_) => {}
        Term::Hash(a) => collect_term_vars_ordered(a, out),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            collect_term_vars_ordered(a, out);
            collect_term_vars_ordered(b, out);
        }
        Term::Kdf(args) | Term::App(_, args) => {
            for a in args {
                collect_term_vars_ordered(a, out);
            }
        }
    }
}

pub(super) fn unify_horn_facts(f1: &HornFact, f2: &HornFact) -> Vec<Subst> {
    match (f1, f2) {
        (HornFact::Attacker(t1), HornFact::Attacker(t2)) => unify_equational(t1, t2),
        (HornFact::Msg(c1, t1), HornFact::Msg(c2, t2)) if c1 == c2 => unify_equational(t1, t2),
        (HornFact::Event(n1, a1), HornFact::Event(n2, a2))
        | (HornFact::State(n1, a1), HornFact::State(n2, a2))
            if n1 == n2 && a1.len() == a2.len() =>
        {
            unify_term_lists_eq(a1, a2)
        }
        _ => Vec::new(),
    }
}

fn match_horn_fact(pat: &HornFact, tgt: &HornFact, subst: &mut Subst) -> bool {
    match (pat, tgt) {
        (HornFact::Attacker(t1), HornFact::Attacker(t2)) => match_term(t1, t2, subst),
        (HornFact::Msg(c1, t1), HornFact::Msg(c2, t2)) if c1 == c2 => match_term(t1, t2, subst),
        (HornFact::Event(n1, a1), HornFact::Event(n2, a2))
        | (HornFact::State(n1, a1), HornFact::State(n2, a2))
            if n1 == n2 && a1.len() == a2.len() =>
        {
            a1.iter().zip(a2.iter()).all(|(x, y)| match_term(x, y, subst))
        }
        _ => false,
    }
}

/// Horn clause: `premises => conclusion`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HornClause {
    pub name: String,
    pub premises: Vec<HornFact>,
    pub conclusion: HornFact,
}

impl HornClause {
    pub fn new(name: impl Into<String>, premises: Vec<HornFact>, conclusion: HornFact) -> Self {
        Self {
            name: name.into(),
            premises,
            conclusion,
        }
    }

    pub fn fact(name: impl Into<String>, conclusion: HornFact) -> Self {
        Self::new(name, Vec::new(), conclusion)
    }
}

/// Resource limits for Horn-clause resolution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HornBudget {
    pub max_clauses: usize,
    pub max_steps: usize,
    pub max_depth: usize,
}

impl Default for HornBudget {
    fn default() -> Self {
        Self {
            max_clauses: 4096,
            max_steps: 20_000,
            max_depth: 12,
        }
    }
}

/// Single step in a reconstructed Horn-clause attack derivation tree.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DerivationStep {
    pub rule_name: String,
    pub premises: Vec<HornFact>,
    pub conclusion: HornFact,
}

/// Verdict returned by Engine A (Horn-clause resolution).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolicVerdict {
    SecrecyVerified {
        clauses_explored: usize,
        steps: usize,
    },
    AttackFound {
        trace: Vec<DerivationStep>,
        derived_fact: HornFact,
    },
    BudgetExhausted {
        clauses_explored: usize,
        steps: usize,
        reason: String,
    },
}

/// Built-in Dolev–Yao intruder clauses covering pair/fst/snd, senc/sdec, aenc/adec,
/// pk, sign/verify, hash, dh_exp, xor, kdf, and bilinear pairing.
pub fn dolev_yao_horn_clauses() -> Vec<HornClause> {
    let x = Term::var("x");
    let y = Term::var("y");
    let z = Term::var("z");
    let m = Term::var("m");
    let k = Term::var("k");
    let sk = Term::var("sk");

    vec![
        HornClause::new(
            "dy_pair",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::pair(x.clone(), y.clone())),
        ),
        HornClause::new(
            "dy_fst",
            vec![HornFact::Attacker(Term::pair(x.clone(), y.clone()))],
            HornFact::Attacker(x.clone()),
        ),
        HornClause::new(
            "dy_snd",
            vec![HornFact::Attacker(Term::pair(x.clone(), y.clone()))],
            HornFact::Attacker(y.clone()),
        ),
        HornClause::new(
            "dy_senc",
            vec![HornFact::Attacker(m.clone()), HornFact::Attacker(k.clone())],
            HornFact::Attacker(Term::senc(m.clone(), k.clone())),
        ),
        HornClause::new(
            "dy_sdec",
            vec![
                HornFact::Attacker(Term::senc(m.clone(), k.clone())),
                HornFact::Attacker(k.clone()),
            ],
            HornFact::Attacker(m.clone()),
        ),
        HornClause::new(
            "dy_aenc",
            vec![HornFact::Attacker(m.clone()), HornFact::Attacker(k.clone())],
            HornFact::Attacker(Term::aenc(m.clone(), k.clone())),
        ),
        HornClause::new(
            "dy_adec",
            vec![
                HornFact::Attacker(Term::aenc(m.clone(), Term::pk(sk.clone()))),
                HornFact::Attacker(sk.clone()),
            ],
            HornFact::Attacker(m.clone()),
        ),
        HornClause::new(
            "dy_pk",
            vec![HornFact::Attacker(sk.clone())],
            HornFact::Attacker(Term::pk(sk.clone())),
        ),
        HornClause::new(
            "dy_sign",
            vec![
                HornFact::Attacker(m.clone()),
                HornFact::Attacker(sk.clone()),
            ],
            HornFact::Attacker(Term::sign(m.clone(), sk.clone())),
        ),
        HornClause::new(
            "dy_verify",
            vec![
                HornFact::Attacker(Term::sign(m.clone(), sk.clone())),
                HornFact::Attacker(Term::pk(sk.clone())),
            ],
            HornFact::Attacker(m.clone()),
        ),
        HornClause::new(
            "dy_hash",
            vec![HornFact::Attacker(m.clone())],
            HornFact::Attacker(Term::hash(m.clone())),
        ),
        HornClause::new(
            "dy_dh_exp",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::dh_exp(x.clone(), y.clone())),
        ),
        HornClause::new(
            "dy_xor",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::xor(x.clone(), y.clone())),
        ),
        HornClause::new(
            "dy_xor_cancel",
            vec![
                HornFact::Attacker(Term::xor(x.clone(), y.clone())),
                HornFact::Attacker(x.clone()),
            ],
            HornFact::Attacker(y.clone()),
        ),
        HornClause::new(
            "dy_kdf1",
            vec![HornFact::Attacker(x.clone())],
            HornFact::Attacker(Term::kdf(vec![x.clone()])),
        ),
        HornClause::new(
            "dy_kdf2",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::kdf(vec![x.clone(), y.clone()])),
        ),
        HornClause::new(
            "dy_kdf3",
            vec![
                HornFact::Attacker(x.clone()),
                HornFact::Attacker(y.clone()),
                HornFact::Attacker(z.clone()),
            ],
            HornFact::Attacker(Term::kdf(vec![x.clone(), y.clone(), z.clone()])),
        ),
        HornClause::new(
            "dy_pair_e",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::pair_e(x, y)),
        ),
    ]
}

#[derive(Debug, Clone)]
pub(super) enum ClauseOrigin {
    Query,
    Base {
        rule_name: String,
    },
    Resolved {
        /// Index of the clause whose selected premise was resolved.
        target_clause: usize,
        /// Index of the saturated clause whose conclusion unified with the premise.
        source_clause: usize,
        /// Applied substitution mapping standardized-apart vars to unified terms.
        subst_on_target: Subst,
        subst_on_source: Subst,
        resolved_fact: HornFact,
    },
}

#[derive(Debug, Clone)]
pub(super) struct InternalClause {
    pub(super) id: usize,
    pub(super) premises: Vec<HornFact>,
    pub(super) conclusion: HornFact,
    pub(super) depth: usize,
    pub(super) origin: ClauseOrigin,
}

impl InternalClause {
    pub(super) fn canonical_signature(&self) -> (Vec<HornFact>, HornFact) {
        let mut ordered_vars = Vec::new();
        self.conclusion.collect_vars_ordered(&mut ordered_vars);
        for p in &self.premises {
            p.collect_vars_ordered(&mut ordered_vars);
        }
        let mut rename = BTreeMap::new();
        for (i, v) in ordered_vars.into_iter().enumerate() {
            rename.insert(v, Term::Var(format!("_c{i}")));
        }
        let mut prems: Vec<HornFact> = self
            .premises
            .iter()
            .map(|p| p.apply_subst(&rename))
            .collect();
        prems.sort();
        prems.dedup();
        (prems, self.conclusion.apply_subst(&rename))
    }

    pub(super) fn simplify(&mut self) {
        self.conclusion = self.conclusion.normalize();
        let mut clean = Vec::with_capacity(self.premises.len());
        for p in self.premises.drain(..) {
            let np = p.normalize();
            // Public constants are trivially known to the Dolev–Yao attacker.
            if matches!(&np, HornFact::Attacker(Term::Pub(_))) {
                continue;
            }
            if !clean.contains(&np) {
                clean.push(np);
            }
        }
        self.premises = clean;
    }

    pub(super) fn is_tautology(&self) -> bool {
        self.premises.contains(&self.conclusion)
    }

    /// Blanchet's ordered selection function:
    /// Never select `Attacker(Var(_))`; prefer non-Attacker facts first, then structured `Attacker(t)`.
    pub(super) fn select_premise(&self) -> Option<usize> {
        if let Some(i) = self
            .premises
            .iter()
            .position(|p| !matches!(p, HornFact::Attacker(_)))
        {
            return Some(i);
        }
        self.premises
            .iter()
            .position(|p| matches!(p, HornFact::Attacker(t) if !matches!(t, Term::Var(_))))
    }

    pub(super) fn max_term_depth(&self) -> usize {
        self.premises
            .iter()
            .map(HornFact::max_depth)
            .chain(std::iter::once(self.conclusion.max_depth()))
            .max()
            .unwrap_or(0)
    }
}

/// Check if clause `a` subsumes clause `b` (i.e. `a σ` has same conclusion as `b`
/// and every premise of `a σ` appears in `b.premises`).
pub(super) fn clause_subsumes(a: &InternalClause, b: &InternalClause) -> bool {
    if a.premises.len() > b.premises.len() {
        return false;
    }
    let mut subst = BTreeMap::new();
    if !match_horn_fact(&a.conclusion, &b.conclusion, &mut subst) {
        return false;
    }
    match_premises_subset(&a.premises, 0, &b.premises, &subst)
}

fn match_premises_subset(
    a_prems: &[HornFact],
    idx: usize,
    b_prems: &[HornFact],
    subst: &Subst,
) -> bool {
    if idx == a_prems.len() {
        return true;
    }
    for bp in b_prems {
        let mut next = subst.clone();
        if match_horn_fact(&a_prems[idx], bp, &mut next)
            && match_premises_subset(a_prems, idx + 1, b_prems, &next)
        {
            return true;
        }
    }
    false
}

pub(super) fn rename_clause_vars(
    premises: &[HornFact],
    conclusion: &HornFact,
    prefix: &str,
) -> (Vec<HornFact>, HornFact, Subst) {
    let mut vars = Vec::new();
    conclusion.collect_vars_ordered(&mut vars);
    for p in premises {
        p.collect_vars_ordered(&mut vars);
    }
    let mut rename = BTreeMap::new();
    for (i, v) in vars.into_iter().enumerate() {
        rename.insert(v, Term::Var(format!("{prefix}_{i}")));
    }
    let np = premises.iter().map(|p| p.apply_subst(&rename)).collect();
    let nc = conclusion.apply_subst(&rename);
    (np, nc, rename)
}

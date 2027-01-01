use std::collections::{BTreeMap, BTreeSet};

use super::intruder::attacker_can_derive_tracked;
use super::msr_types::{MsrFact, MsrInitialState, MsrRule};
use super::term::Term;
use super::unify::{apply_subst, compose_subst, unify_equational, Subst};

pub(super) fn collect_public_atoms_initial(init: &MsrInitialState, out: &mut BTreeSet<Term>) {
    for f in init.linear_facts.iter().chain(init.persist_facts.iter()) {
        collect_public_atoms_fact(f, out);
    }
    for t in &init.initial_knowledge {
        collect_public_atoms_term(t, out);
    }
}

pub(super) fn collect_public_atoms_rule(rule: &MsrRule, out: &mut BTreeSet<Term>) {
    for f in rule
        .premises
        .iter()
        .chain(rule.actions.iter())
        .chain(rule.conclusions.iter())
    {
        collect_public_atoms_fact(f, out);
    }
}

fn collect_public_atoms_fact(fact: &MsrFact, out: &mut BTreeSet<Term>) {
    match fact {
        MsrFact::Fr(t) | MsrFact::Out(t) | MsrFact::In(t) | MsrFact::K(t) => {
            collect_public_atoms_term(t, out);
        }
        MsrFact::Linear(_, args) | MsrFact::Persist(_, args) | MsrFact::Action(_, args) => {
            for a in args {
                collect_public_atoms_term(a, out);
            }
        }
    }
}

fn collect_public_atoms_term(term: &Term, out: &mut BTreeSet<Term>) {
    match term {
        Term::Pub(_) => {
            out.insert(term.clone());
        }
        Term::Hash(a) => collect_public_atoms_term(a, out),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            collect_public_atoms_term(a, out);
            collect_public_atoms_term(b, out);
        }
        Term::Kdf(args) | Term::App(_, args) => {
            for a in args {
                collect_public_atoms_term(a, out);
            }
        }
        Term::Var(_) | Term::Fresh(_, _) => {}
    }
}

pub(super) fn build_intruder_synth_pools(
    knowledge: &BTreeSet<Term>,
    uses_dh: bool,
) -> (Vec<Term>, Vec<Term>) {
    let mut nested = Vec::new();
    let mut nested_seen = BTreeSet::new();

    // 1. Prioritize active DH MITM share `g^att_e` when protocol uses DH
    if uses_dh {
        let att_dh = Term::dh_exp(Term::generator(), Term::pub_const("att_e")).normalize();
        if nested_seen.insert(att_dh.clone()) {
            nested.push(att_dh);
        }
    }
    // 2. All leaked/known fresh nonces & keys in `K`
    for t in knowledge {
        if matches!(t, Term::Fresh(_, _)) && nested_seen.insert(t.clone()) {
            nested.push(t.clone());
        }
    }
    // 3. All known DH public shares in `K`
    for t in knowledge {
        if matches!(t, Term::DhExp(_, _)) && nested_seen.insert(t.clone()) {
            nested.push(t.clone());
        }
    }
    // 4. Representative attacker-chosen public value (symmetry-reduced for interchangeable Pubs)
    let att_val = Term::pub_const("att_val");
    if nested_seen.insert(att_val.clone()) {
        nested.push(att_val);
    }

    // Top-level pool additionally includes known public keys & opaque blobs (ciphertexts/hashes/kdfs)
    let mut top = nested.clone();
    let mut top_seen = nested_seen;
    for t in knowledge {
        if matches!(
            t,
            Term::App(_, _)
                | Term::AEnc(_, _)
                | Term::SEnc(_, _)
                | Term::Sign(_, _)
                | Term::Hash(_)
                | Term::Kdf(_)
        ) && top_seen.insert(t.clone())
        {
            top.push(t.clone());
        }
    }

    (top, nested)
}

/// Pattern-guided Dolev–Yao active intruder message synthesis:
/// returns all substitutions `σ` such that `apply_subst(pat, σ)` is derivable from `K`.
pub(super) fn synthesize_pattern(
    pat: &Term,
    knowledge: &BTreeSet<Term>,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
) -> Vec<Subst> {
    let mut results = Vec::new();
    let mut seen = BTreeSet::new();
    let norm = pat.normalize();
    let pool = if matches!(norm, Term::Var(_)) {
        top_pool
    } else {
        nested_pool
    };
    synthesize_rec(&norm, knowledge, pool, 6, limit, &mut seen, &mut results, truncated);
    results
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rec(
    pat: &Term,
    knowledge: &BTreeSet<Term>,
    synth_pool: &[Term],
    depth: usize,
    limit: usize,
    seen: &mut BTreeSet<Subst>,
    out: &mut Vec<Subst>,
    truncated: &mut bool,
) {
    if out.len() >= limit {
        return;
    }

    // Fast path: ground pattern — simply check derivability in Dolev–Yao algebra!
    if pat.is_ground() {
        if attacker_can_derive_tracked(knowledge, pat, truncated) {
            let empty = BTreeMap::new();
            if seen.insert(empty.clone()) {
                out.push(empty);
            }
        }
        return;
    }

    if depth == 0 {
        *truncated = true;
        return;
    }

    // 1. Direct unification against every known term in `K` (replay / forwarding / MITM relay)
    //    Skip for bare `Var(_)` — handled via the symmetry-reduced `synth_pool` below.
    if !matches!(pat, Term::Var(_)) {
        for k_term in knowledge {
            for u in unify_equational(pat, k_term) {
                if seen.insert(u.clone()) {
                    out.push(u);
                    if out.len() >= limit {
                        return;
                    }
                }
            }
        }
    }

    // 2. Structural Dolev–Yao synthesis
    match pat {
        Term::Var(v) => {
            for cand in synth_pool {
                let mut s = BTreeMap::new();
                s.insert(v.clone(), cand.clone());
                if seen.insert(s.clone()) {
                    out.push(s);
                    if out.len() >= limit {
                        return;
                    }
                }
            }
        }
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            // Synthesize the more constrained / ground subterm first (e.g. encryption key!)
            let (first, second) = if b.is_ground() && !a.is_ground() {
                (b.as_ref(), a.as_ref())
            } else {
                (a.as_ref(), b.as_ref())
            };
            let mut s1_list = Vec::new();
            let mut s1_seen = BTreeSet::new();
            synthesize_rec(
                first,
                knowledge,
                synth_pool,
                depth - 1,
                limit,
                &mut s1_seen,
                &mut s1_list,
                truncated,
            );
            for s1 in s1_list {
                let next_second = apply_subst(second, &s1);
                let mut s2_list = Vec::new();
                let mut s2_seen = BTreeSet::new();
                synthesize_rec(
                    &next_second,
                    knowledge,
                    synth_pool,
                    depth - 1,
                    limit,
                    &mut s2_seen,
                    &mut s2_list,
                    truncated,
                );
                for s2 in s2_list {
                    let combined = compose_subst(&s1, &s2);
                    if seen.insert(combined.clone()) {
                        out.push(combined);
                        if out.len() >= limit {
                            return;
                        }
                    }
                }
            }
        }
        Term::Hash(a) => {
            synthesize_rec(a, knowledge, synth_pool, depth - 1, limit, seen, out, truncated);
        }
        Term::Kdf(args) => {
            synthesize_list(
                args,
                0,
                BTreeMap::new(),
                knowledge,
                synth_pool,
                depth - 1,
                limit,
                seen,
                out,
                truncated,
            );
        }
        Term::App(name, args)
            if matches!(name.as_str(), "pk" | "pair_e" | "dec" | "inc" | "tag" | "mac") =>
        {
            synthesize_list(
                args,
                0,
                BTreeMap::new(),
                knowledge,
                synth_pool,
                depth - 1,
                limit,
                seen,
                out,
                truncated,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_list(
    pats: &[Term],
    idx: usize,
    cur: Subst,
    knowledge: &BTreeSet<Term>,
    synth_pool: &[Term],
    depth: usize,
    limit: usize,
    seen: &mut BTreeSet<Subst>,
    out: &mut Vec<Subst>,
    truncated: &mut bool,
) {
    if out.len() >= limit {
        return;
    }
    if idx == pats.len() {
        if seen.insert(cur.clone()) {
            out.push(cur);
        }
        return;
    }
    let next_pat = apply_subst(&pats[idx], &cur);
    let mut sub_list = Vec::new();
    let mut sub_seen = BTreeSet::new();
    synthesize_rec(
        &next_pat,
        knowledge,
        synth_pool,
        depth,
        limit,
        &mut sub_seen,
        &mut sub_list,
        truncated,
    );
    for s in sub_list {
        let combined = compose_subst(&cur, &s);
        synthesize_list(
            pats,
            idx + 1,
            combined,
            knowledge,
            synth_pool,
            depth,
            limit,
            seen,
            out,
            truncated,
        );
        if out.len() >= limit {
            return;
        }
    }
}

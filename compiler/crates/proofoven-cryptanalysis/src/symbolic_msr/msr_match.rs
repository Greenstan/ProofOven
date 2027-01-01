use std::collections::BTreeMap;

use super::msr_engine::MsrState;
use super::msr_synth::synthesize_pattern;
use super::msr_types::{MsrFact, MsrRule};
use super::term::Term;
use super::unify::{compose_subst, unify_equational, unify_term_lists_eq, Subst};

/// Find all valid ground firings of `rule` in `state`, enforcing strict linear-fact consumption
/// and Dolev–Yao pattern-guided intruder message synthesis for `In(...)` / `K(...)`.
pub(super) fn find_rule_firings_tracked(
    state: &MsrState,
    rule: &MsrRule,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
) -> Vec<(Subst, Vec<MsrFact>, BTreeMap<MsrFact, usize>)> {
    let mut synth_truncated = false;
    let out = find_rule_firings_tracked_with_synth(
        state,
        rule,
        top_pool,
        nested_pool,
        limit,
        truncated,
        &mut synth_truncated,
    );
    if synth_truncated {
        *truncated = true;
    }
    out
}

pub(super) fn find_rule_firings_tracked_with_synth(
    state: &MsrState,
    rule: &MsrRule,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
    synth_truncated: &mut bool,
) -> Vec<(Subst, Vec<MsrFact>, BTreeMap<MsrFact, usize>)> {
    // Order premises for maximal pruning: Linear -> Persist -> Fr -> In/K
    let mut linear_prems = Vec::new();
    let mut persist_prems = Vec::new();
    let mut fr_prems = Vec::new();
    let mut net_prems = Vec::new();

    for p in &rule.premises {
        match p {
            MsrFact::Linear(_, _) => linear_prems.push(p.clone()),
            MsrFact::Persist(_, _) => persist_prems.push(p.clone()),
            MsrFact::Fr(_) => fr_prems.push(p.clone()),
            MsrFact::In(_) | MsrFact::K(_) => net_prems.push(p.clone()),
            MsrFact::Out(_) | MsrFact::Action(_, _) => {}
        }
    }

    let ordered: Vec<MsrFact> = linear_prems
        .into_iter()
        .chain(persist_prems)
        .chain(fr_prems)
        .chain(net_prems)
        .collect();

    let fire_idx = *state.rule_counts.get(&rule.name).unwrap_or(&0);
    let mut out = Vec::new();
    match_rule_premises_rec(
        state,
        &rule.name,
        fire_idx,
        &ordered,
        0,
        BTreeMap::new(),
        state.linear_facts.clone(),
        Vec::new(),
        top_pool,
        nested_pool,
        limit,
        truncated,
        synth_truncated,
        &mut out,
    );
    out
}

#[allow(clippy::too_many_arguments)]
fn match_rule_premises_rec(
    state: &MsrState,
    rule_name: &str,
    fire_idx: u32,
    premises: &[MsrFact],
    idx: usize,
    subst: Subst,
    rem_linear: BTreeMap<MsrFact, usize>,
    consumed: Vec<MsrFact>,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
    synth_truncated: &mut bool,
    out: &mut Vec<(Subst, Vec<MsrFact>, BTreeMap<MsrFact, usize>)>,
) {
    if *truncated {
        return;
    }
    if idx == premises.len() {
        if out.len() >= limit {
            *truncated = true;
            return;
        }
        out.push((subst, consumed, rem_linear));
        return;
    }

    let prem = premises[idx].apply_subst(&subst);
    match prem {
        MsrFact::Linear(ref pname, ref pargs) => {
            let candidates: Vec<MsrFact> = rem_linear
                .iter()
                .filter_map(|(f, &count)| {
                    if count > 0 {
                        if let MsrFact::Linear(fn_name, fargs) = f {
                            if fn_name == pname && fargs.len() == pargs.len() {
                                return Some(f.clone());
                            }
                        }
                    }
                    None
                })
                .collect();

            for cand in candidates {
                if let MsrFact::Linear(_, cargs) = &cand {
                    for u in unify_term_lists_eq(pargs, cargs) {
                        let next_subst = compose_subst(&subst, &u);
                        let mut next_linear = rem_linear.clone();
                        if let Some(c) = next_linear.get_mut(&cand) {
                            *c -= 1;
                            if *c == 0 {
                                next_linear.remove(&cand);
                            }
                        }
                        let mut next_consumed = consumed.clone();
                        next_consumed.push(cand.clone());
                        match_rule_premises_rec(
                            state,
                            rule_name,
                            fire_idx,
                            premises,
                            idx + 1,
                            next_subst,
                            next_linear,
                            next_consumed,
                            top_pool,
                            nested_pool,
                            limit,
                            truncated,
                            synth_truncated,
                            out,
                        );
                        if *truncated {
                            return;
                        }
                    }
                }
            }
        }
        MsrFact::Persist(ref pname, ref pargs) => {
            for cand in &state.persist_facts {
                if let MsrFact::Persist(fn_name, cargs) = cand {
                    if fn_name == pname && cargs.len() == pargs.len() {
                        for u in unify_term_lists_eq(pargs, cargs) {
                            let next_subst = compose_subst(&subst, &u);
                            match_rule_premises_rec(
                                state,
                                rule_name,
                                fire_idx,
                                premises,
                                idx + 1,
                                next_subst,
                                rem_linear.clone(),
                                consumed.clone(),
                                top_pool,
                                nested_pool,
                                limit,
                                truncated,
                                synth_truncated,
                                out,
                            );
                            if *truncated {
                                return;
                            }
                        }
                    }
                }
            }
        }
        MsrFact::Fr(ref term) => {
            // Check if explicit linear `Fr` tokens exist in state; if so consume them,
            // otherwise instantiate `Fr(Var(v))` deterministically as a fresh term.
            let explicit_frs: Vec<MsrFact> = rem_linear
                .iter()
                .filter_map(|(f, &count)| {
                    if count > 0 && matches!(f, MsrFact::Fr(_)) {
                        Some(f.clone())
                    } else {
                        None
                    }
                })
                .collect();

            if !explicit_frs.is_empty() && !matches!(term, Term::Var(_)) {
                for cand in explicit_frs {
                    if let MsrFact::Fr(ct) = &cand {
                        for u in unify_equational(term, ct) {
                            let next_subst = compose_subst(&subst, &u);
                            let mut next_linear = rem_linear.clone();
                            if let Some(c) = next_linear.get_mut(&cand) {
                                *c -= 1;
                                if *c == 0 {
                                    next_linear.remove(&cand);
                                }
                            }
                            let mut next_consumed = consumed.clone();
                            next_consumed.push(cand.clone());
                            match_rule_premises_rec(
                                state,
                                rule_name,
                                fire_idx,
                                premises,
                                idx + 1,
                                next_subst,
                                next_linear,
                                next_consumed,
                                top_pool,
                                nested_pool,
                                limit,
                                truncated,
                                synth_truncated,
                                out,
                            );
                            if *truncated {
                                return;
                            }
                        }
                    }
                }
            } else if let Term::Var(v) = term {
                let fresh = Term::Fresh(format!("{rule_name}_{v}"), fire_idx);
                let mut single = BTreeMap::new();
                single.insert(v.clone(), fresh.clone());
                let next_subst = compose_subst(&subst, &single);
                let mut next_consumed = consumed.clone();
                next_consumed.push(MsrFact::Fr(fresh));
                match_rule_premises_rec(
                    state,
                    rule_name,
                    fire_idx,
                    premises,
                    idx + 1,
                    next_subst,
                    rem_linear,
                    next_consumed,
                    top_pool,
                    nested_pool,
                    limit,
                    truncated,
                    synth_truncated,
                    out,
                );
            } else {
                // Ground Fr fact not present in explicit linear facts: only match if present
                for cand in explicit_frs {
                    if let MsrFact::Fr(ct) = &cand {
                        if ct == term {
                            let mut next_linear = rem_linear.clone();
                            if let Some(c) = next_linear.get_mut(&cand) {
                                *c -= 1;
                                if *c == 0 {
                                    next_linear.remove(&cand);
                                }
                            }
                            let mut next_consumed = consumed.clone();
                            next_consumed.push(cand.clone());
                            match_rule_premises_rec(
                                state,
                                rule_name,
                                fire_idx,
                                premises,
                                idx + 1,
                                subst.clone(),
                                next_linear,
                                next_consumed,
                                top_pool,
                                nested_pool,
                                limit,
                                truncated,
                                synth_truncated,
                                out,
                            );
                            if *truncated {
                                return;
                            }
                        }
                    }
                }
            }
        }
        MsrFact::In(ref pat) | MsrFact::K(ref pat) => {
            let synth_limit = limit.saturating_sub(out.len()).saturating_add(1);
            let synth_substs = synthesize_pattern(
                pat,
                &state.knowledge,
                top_pool,
                nested_pool,
                synth_limit,
                synth_truncated,
            );
            let synth_hit_cap = synth_substs.len() >= synth_limit;
            for u in synth_substs {
                let next_subst = compose_subst(&subst, &u);
                match_rule_premises_rec(
                    state,
                    rule_name,
                    fire_idx,
                    premises,
                    idx + 1,
                    next_subst,
                    rem_linear.clone(),
                    consumed.clone(),
                    top_pool,
                    nested_pool,
                    limit,
                    truncated,
                    synth_truncated,
                    out,
                );
                if *truncated {
                    return;
                }
            }
            if synth_hit_cap {
                *truncated = true;
            }
        }
        MsrFact::Out(_) | MsrFact::Action(_, _) => {
            match_rule_premises_rec(
                state,
                rule_name,
                fire_idx,
                premises,
                idx + 1,
                subst,
                rem_linear,
                consumed,
                top_pool,
                nested_pool,
                limit,
                truncated,
                synth_truncated,
                out,
            );
        }
    }
}

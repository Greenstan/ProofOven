use super::replay::replay_trace_with_facts;
use crate::lang::{
    extract_subtree, parse_expr, recexpr_free_vars, root_id, CryptoAnalysis, CryptoLang,
};
use crate::relational::RelationalFactStore;
use crate::rules::decode_egg_rule_name;
use crate::types::{EquivOutcome, RewriteProofTrace, RewriteStep};
use egg::{AstSize, EGraph, Extractor, FlatTerm, Language, RecExpr, Symbol};

#[derive(Clone, Copy)]
enum RuleDir {
    Forward,
    Backward,
}

fn decode_with_dir(raw_rule: Symbol, direction: RuleDir) -> (String, &'static str) {
    match direction {
        RuleDir::Forward => decode_egg_rule_name(raw_rule),
        RuleDir::Backward => {
            let (base, orig_dir) = decode_egg_rule_name(raw_rule);
            let flipped = if orig_dir == "forward" { "backward" } else { "forward" };
            (base, flipped)
        }
    }
}

fn extract_trace_steps(
    search_from: &RecExpr<CryptoLang>,
    search_to: &RecExpr<CryptoLang>,
    egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
) -> Result<(Vec<RewriteStep>, Vec<String>), String> {
    let mut explanation = egraph.explain_equivalence(search_from, search_to);
    let flat = explanation.make_flat_explanation();

    let mut steps = Vec::new();
    let mut used_rules = Vec::new();
    let flat_strs: Vec<String> = flat.iter().map(|t| t.remove_rewrites().to_string()).collect();
    let mut i = 0usize;
    while i + 1 < flat.len() {
        let before = flat_strs[i].clone();
        let after = flat_strs[i + 1].clone();
        let Some((raw_rule, direction)) = extract_rule_annotation(&flat[i + 1]) else {
            return Err(format!(
                "internal error: missing rule annotation between '{before}' and '{after}'"
            ));
        };
        let (rule_id, dir_str) = decode_with_dir(raw_rule, direction);
        // If `rw_dead_sample_elim` picks a dirty representative `B` that simplifies to `clean_expr`
        // matching a later node `flat_strs[j]` (`j > i + 1`), splice `B => clean_expr` inside the
        // `sample` body, eliminate the dead sample, and skip the redundant detour up to `j`!
        if let Some((expanded, jump_to)) = try_expand_dead_sample(
            &rule_id,
            dir_str,
            &before,
            &flat_strs,
            i + 1,
            egraph,
        ) {
            for st in expanded {
                if !used_rules.contains(&st.rule_id) {
                    used_rules.push(st.rule_id.clone());
                }
                steps.push(st);
            }
            i = jump_to;
            continue;
        }
        if !used_rules.contains(&rule_id) {
            used_rules.push(rule_id.clone());
        }
        steps.push(RewriteStep {
            rule_id,
            direction: dir_str.to_string(),
            before,
            after,
        });
        i += 1;
    }

    Ok((steps, used_rules))
}

pub(super) fn build_proved_trace(
    orig_lhs: &RecExpr<CryptoLang>,
    orig_rhs: &RecExpr<CryptoLang>,
    search_lhs: &RecExpr<CryptoLang>,
    search_rhs: &RecExpr<CryptoLang>,
    replay_facts: Option<&RelationalFactStore>,
    egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
) -> EquivOutcome {
    // 1. Primary direction: extract `search_lhs ->* search_rhs` and verify forward-closed replay.
    let fwd_err = match extract_trace_steps(search_lhs, search_rhs, egraph) {
        Ok((steps, used_rules)) => {
            let trace = RewriteProofTrace {
                lhs: orig_lhs.to_string(),
                rhs: orig_rhs.to_string(),
                steps,
                used_rules,
                replayed_valid: false,
                reversed: false,
            };
            match replay_trace_with_facts(&trace, replay_facts) {
                Ok(()) => {
                    return EquivOutcome::Proved(RewriteProofTrace {
                        replayed_valid: true,
                        ..trace
                    });
                }
                Err(reason) => format!("extracted proof trace failed independent replay: {reason}"),
            }
        }
        Err(reason) => reason,
    };

    // 2. G13 (RT-5-1): Symmetric reverse extraction `search_rhs ->* search_lhs`.
    // When forward extraction walks a metavariable-dropping rule backward (e.g. `0` ~>
    // `(sample a $zq$q (sub a a))`), extracting in the reverse direction yields a clean,
    // closed-metavariable trace (`(sub a a) -> 0`, `(sample a $zq$q 0) -> 0`) with `reversed: true`.
    if let Ok((rev_steps, rev_used_rules)) = extract_trace_steps(search_rhs, search_lhs, egraph) {
        let rev_trace = RewriteProofTrace {
            lhs: orig_lhs.to_string(),
            rhs: orig_rhs.to_string(),
            steps: rev_steps,
            used_rules: rev_used_rules,
            replayed_valid: false,
            reversed: true,
        };
        if replay_trace_with_facts(&rev_trace, replay_facts).is_ok() {
            return EquivOutcome::Proved(RewriteProofTrace {
                replayed_valid: true,
                ..rev_trace
            });
        }
    }

    EquivOutcome::NotEquivalent { reason: fwd_err }
}

/// When `egg` fires `rw_dead_sample_elim` / `rw_dead_sample_elim_zq` on a body `B` that shares
/// an e-class with a syntactically `k`-free representative `B'` (e.g. `(xor k k)` and `0`),
/// splice the congruence proof `B => ... => B'` inside `(sample k U _)` BEFORE eliminating the
/// dead sample, so every emitted step is syntactically valid under `replay_trace`.
/// Returns `(steps, next_flat_index)`.
fn try_expand_dead_sample(
    rule_id: &str,
    dir_str: &str,
    before_s: &str,
    flat_strs: &[String],
    after_idx: usize,
    egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
) -> Option<(Vec<RewriteStep>, usize)> {
    if rule_id != "rw_dead_sample_elim"
        && rule_id != "rw_dead_sample_elim_zq"
        && rule_id != "rw_sample_unused_elim"
    {
        return None;
    }
    if dir_str != "forward" {
        return None;
    }
    let before = parse_expr(before_s).ok()?;
    let br = root_id(&before);
    let CryptoLang::Sample([var_id, dist_id, body_id]) = before[br] else {
        return None;
    };
    let CryptoLang::Symbol(k_sym) = before[var_id] else {
        return None;
    };
    let body_expr = extract_subtree(&before, body_id);
    if !recexpr_free_vars(&body_expr).contains(&k_sym) {
        return None;
    }
    let body_eid = egraph.lookup_expr(&body_expr)?;
    let dist_tok = before[dist_id].to_string();
    let body_canonical = egraph.find(body_eid);
    let mut best_clean: Option<RecExpr<CryptoLang>> = None;
    for node in &egraph[body_canonical].nodes {
        if node.children().is_empty() {
            let mut cand = RecExpr::default();
            cand.add(node.clone());
            if !recexpr_free_vars(&cand).contains(&k_sym) {
                best_clean = Some(cand);
                break;
            }
        }
    }
    if best_clean.is_none() {
        // General case: the body e-class has a clean representative of its own
        // (e.g. an inner masked sample simplified to `(sample k d k)`), not just a
        // childless representative. Extract the smallest term from the e-class and
        // verify it no longer depends on the dead binder.
        let extractor = Extractor::new(egraph, AstSize);
        let (_cost, cand) = extractor.find_best(body_canonical);
        if !recexpr_free_vars(&cand).contains(&k_sym) {
            best_clean = Some(cand);
        }
    }
    let clean_expr = best_clean?;
    let clean_str = clean_expr.to_string();

    let mut out = Vec::new();
    let mut sub_expl = egraph.explain_equivalence(&body_expr, &clean_expr);
    for pair in sub_expl.make_flat_explanation().windows(2) {
        let sb = pair[0].remove_rewrites().to_string();
        let sa = pair[1].remove_rewrites().to_string();
        let (raw_rule, direction) = extract_rule_annotation(&pair[1])?;
        let (rid, d) = decode_with_dir(raw_rule, direction);
        out.push(RewriteStep {
            rule_id: rid,
            direction: d.to_string(),
            before: format!("(sample {k_sym} {dist_tok} {sb})"),
            after: format!("(sample {k_sym} {dist_tok} {sa})"),
        });
    }
    out.push(RewriteStep {
        rule_id: rule_id.to_string(),
        direction: "forward".to_string(),
        before: format!("(sample {k_sym} {dist_tok} {clean_str})"),
        after: clean_str.clone(),
    });

    // If `clean_str` matches a later node in `flat_strs`, jump straight to it (avoiding any detour).
    if let Some(rel) = flat_strs[after_idx..].iter().rposition(|s| *s == clean_str) {
        return Some((out, after_idx + rel));
    }

    let after = parse_expr(&flat_strs[after_idx]).ok()?;
    let mut tail_expl = egraph.explain_equivalence(&clean_expr, &after);
    for pair in tail_expl.make_flat_explanation().windows(2) {
        let sb = pair[0].remove_rewrites().to_string();
        let sa = pair[1].remove_rewrites().to_string();
        let (raw_rule, direction) = extract_rule_annotation(&pair[1])?;
        let (rid, d) = decode_with_dir(raw_rule, direction);
        out.push(RewriteStep {
            rule_id: rid,
            direction: d.to_string(),
            before: sb,
            after: sa,
        });
    }
    Some((out, after_idx))
}

fn extract_rule_annotation(term: &FlatTerm<CryptoLang>) -> Option<(Symbol, RuleDir)> {
    if let Some(sym) = term.forward_rule {
        return Some((sym, RuleDir::Forward));
    }
    if let Some(sym) = term.backward_rule {
        return Some((sym, RuleDir::Backward));
    }
    for child in &term.children {
        if let Some(found) = extract_rule_annotation(child) {
            return Some(found);
        }
    }
    None
}

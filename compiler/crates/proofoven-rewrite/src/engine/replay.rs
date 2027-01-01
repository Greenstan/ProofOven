use super::side_conditions::check_rule_side_condition;
use crate::lang::{alpha_equiv, parse_expr, root_id, CryptoLang};
use crate::relational::RelationalFactStore;
use crate::rules::rule_manifest;
use crate::types::RewriteProofTrace;
use egg::{ENodeOrVar, Id, Language, Pattern, PatternAst, RecExpr, Var};
use std::collections::{BTreeMap, BTreeSet};

// ── Independent Trace Replayer ──────────────────────────────────────────────

/// Independently replay and validate an extracted `RewriteProofTrace` without trusting `egg`.
/// Verifies:
/// - Every `rule_id` is registered in `rule_manifest()`.
/// - `used_rules` and step `rule_id`s are consistent.
/// - Step chain endpoints match `lhs` and `rhs` (up to capture-avoiding alpha-equivalence).
/// - Consecutive steps chain exactly (`steps[i].after == steps[i+1].before`).
/// - Every single step is a valid 1-position rewrite matching the rule pattern AND its semantic side-condition.
pub fn replay_trace(trace: &RewriteProofTrace) -> Result<(), String> {
    replay_trace_with_facts(trace, None)
}

/// Independently replay and validate an extracted `RewriteProofTrace`, additionally checking
/// relational stateful-frame predicates (`fresh`, `disjoint`, `indep`, `pure`) against `facts`
/// when provided.
pub fn replay_trace_with_facts(
    trace: &RewriteProofTrace,
    facts: Option<&RelationalFactStore>,
) -> Result<(), String> {
    let manifest: BTreeMap<String, _> = rule_manifest()
        .into_iter()
        .map(|m| (m.id.clone(), m))
        .collect();

    let is_known_rule = |id: &str| manifest.contains_key(id) || id == "rw_effect_sample_swap";

    for r in &trace.used_rules {
        if !is_known_rule(r) {
            return Err(format!("unregistered rule '{r}' in used_rules"));
        }
    }

    let lhs_expr = parse_expr(&trace.lhs)?;
    let rhs_expr = parse_expr(&trace.rhs)?;

    if trace.steps.is_empty() {
        if !alpha_equiv(&lhs_expr, &rhs_expr) {
            return Err(format!(
                "empty proof trace cannot equate non-alpha-equivalent terms '{}' and '{}'",
                trace.lhs, trace.rhs
            ));
        }
        return Ok(());
    }

    let (expected_start, expected_end) = if trace.reversed {
        (&rhs_expr, &lhs_expr)
    } else {
        (&lhs_expr, &rhs_expr)
    };

    let first_before = parse_expr(&trace.steps[0].before)?;
    if !alpha_equiv(expected_start, &first_before) {
        return Err(format!(
            "trace start '{}' does not match {} '{}'",
            trace.steps[0].before,
            if trace.reversed { "rhs" } else { "lhs" },
            if trace.reversed { &trace.rhs } else { &trace.lhs }
        ));
    }

    let last_step = trace
        .steps
        .last()
        .ok_or_else(|| "trace unexpectedly empty".to_string())?;
    let last_after = parse_expr(&last_step.after)?;
    if !alpha_equiv(expected_end, &last_after) {
        return Err(format!(
            "trace end '{}' does not match {} '{}'",
            last_step.after,
            if trace.reversed { "lhs" } else { "rhs" },
            if trace.reversed { &trace.lhs } else { &trace.rhs }
        ));
    }

    for (idx, step) in trace.steps.iter().enumerate() {
        let (lhs_pat_str, rhs_pat_str) = if let Some(meta) = manifest.get(&step.rule_id) {
            (meta.lhs_pattern.as_str(), meta.rhs_pattern.as_str())
        } else if step.rule_id == "rw_effect_sample_swap" {
            (
                "(effect_bind ?y ?e (sample ?x ?d ?b))",
                "(sample ?x ?d (effect_bind ?y ?e ?b))",
            )
        } else {
            return Err(format!("step {idx}: unregistered rule_id '{}'", step.rule_id));
        };
        if !trace.used_rules.contains(&step.rule_id) {
            return Err(format!(
                "step {idx}: rule_id '{}' missing from used_rules",
                step.rule_id
            ));
        }
        if step.direction != "forward" && step.direction != "backward" {
            return Err(format!(
                "step {idx}: invalid direction '{}' (expected 'forward' or 'backward')",
                step.direction
            ));
        }

        let before = parse_expr(&step.before)?;
        let after = parse_expr(&step.after)?;

        if idx > 0 {
            let prev_after = parse_expr(&trace.steps[idx - 1].after)?;
            if prev_after.to_string() != before.to_string() {
                return Err(format!(
                    "step {idx}: broken chain; previous after '{}' != current before '{}'",
                    trace.steps[idx - 1].after,
                    step.before
                ));
            }
        }

        let (src_pat_str, dst_pat_str) = if step.direction == "forward" {
            (lhs_pat_str, rhs_pat_str)
        } else {
            (rhs_pat_str, lhs_pat_str)
        };
        let src_pat: Pattern<CryptoLang> = src_pat_str
            .parse()
            .map_err(|e| format!("invalid rule lhs pattern '{src_pat_str}': {e}"))?;
        let dst_pat: Pattern<CryptoLang> = dst_pat_str
            .parse()
            .map_err(|e| format!("invalid rule rhs pattern '{dst_pat_str}': {e}"))?;

        // G13 (RT-5-1): Reject any step whose target pattern introduces metavariables absent
        // from its source pattern (e.g. backward application of `rw_sub_self`, `rw_xor_self`,
        // `rw_dead_sample_elim`, `rw_dead_sample_elim_zq`, `rw_mod_mul_zero`).
        if !pattern_is_metavar_closed(&src_pat.ast, &dst_pat.ast) {
            return Err(format!(
                "step {idx}: rule '{}' in '{}' direction introduces unbound metavariable(s) absent from source pattern",
                step.rule_id, step.direction
            ));
        }

        if !verify_single_step(
            &step.rule_id,
            &step.direction,
            &src_pat.ast,
            &dst_pat.ast,
            &before,
            root_id(&before),
            &after,
            root_id(&after),
            facts,
        ) {
            return Err(format!(
                "step {idx}: invalid {} application of '{}' from '{}' to '{}'",
                step.direction, step.rule_id, step.before, step.after
            ));
        }
    }

    Ok(())
}

fn pattern_is_metavar_closed(
    src_pat: &PatternAst<CryptoLang>,
    dst_pat: &PatternAst<CryptoLang>,
) -> bool {
    let mut src_vars = BTreeSet::new();
    for node in src_pat.as_ref() {
        if let ENodeOrVar::Var(v) = node {
            src_vars.insert(*v);
        }
    }
    for node in dst_pat.as_ref() {
        if let ENodeOrVar::Var(v) = node {
            if !src_vars.contains(v) {
                return false;
            }
        }
    }
    true
}

/// Verify that `after[a_id]` is obtained from `before[b_id]` by applying `(src_pat -> dst_pat)`
/// (with `rule_id`'s semantic side-condition) at **exactly one** subtree position, leaving all
/// surrounding context strictly identical.
#[allow(clippy::too_many_arguments)]
fn verify_single_step(
    rule_id: &str,
    direction: &str,
    src_pat: &PatternAst<CryptoLang>,
    dst_pat: &PatternAst<CryptoLang>,
    before: &RecExpr<CryptoLang>,
    b_id: Id,
    after: &RecExpr<CryptoLang>,
    a_id: Id,
    facts: Option<&RelationalFactStore>,
) -> bool {
    // Try matching the rewrite right at this node.
    let mut env = BTreeMap::new();
    let src_root = Id::from(src_pat.as_ref().len() - 1);
    let dst_root = Id::from(dst_pat.as_ref().len() - 1);
    let mut after_env = BTreeMap::new();
    if match_pattern(src_pat, src_root, before, b_id, &mut env)
        && check_pattern_instantiation(dst_pat, dst_root, after, a_id, before, &env)
        && match_pattern(dst_pat, dst_root, after, a_id, &mut after_env)
        && check_rule_side_condition(
            rule_id,
            direction,
            src_pat,
            dst_pat,
            before,
            &env,
            after,
            &after_env,
            facts,
        )
    {
        return true;
    }

    // Otherwise, recurse into exactly ONE differing child while all other children match identically.
    let bn = &before[b_id];
    let an = &after[a_id];
    if !bn.matches(an) {
        return false;
    }
    let bc = bn.children();
    let ac = an.children();
    if bc.len() != ac.len() {
        return false;
    }

    let mut diff_indices = Vec::new();
    for (i, (&bc_id, &ac_id)) in bc.iter().zip(ac.iter()).enumerate() {
        if !subtrees_equal(before, bc_id, after, ac_id) {
            diff_indices.push(i);
        }
    }

    if diff_indices.len() != 1 {
        return false;
    }
    let i = diff_indices[0];
    verify_single_step(
        rule_id,
        direction,
        src_pat,
        dst_pat,
        before,
        bc[i],
        after,
        ac[i],
        facts,
    )
}

fn subtrees_equal(e1: &RecExpr<CryptoLang>, id1: Id, e2: &RecExpr<CryptoLang>, id2: Id) -> bool {
    let n1 = &e1[id1];
    let n2 = &e2[id2];
    if !n1.matches(n2) {
        return false;
    }
    n1.children()
        .iter()
        .zip(n2.children().iter())
        .all(|(&c1, &c2)| subtrees_equal(e1, c1, e2, c2))
}

fn match_pattern(
    pat: &PatternAst<CryptoLang>,
    p_id: Id,
    expr: &RecExpr<CryptoLang>,
    e_id: Id,
    env: &mut BTreeMap<Var, Id>,
) -> bool {
    match &pat[p_id] {
        ENodeOrVar::Var(v) => {
            if let Some(&bound_id) = env.get(v) {
                subtrees_equal(expr, bound_id, expr, e_id)
            } else {
                env.insert(*v, e_id);
                true
            }
        }
        ENodeOrVar::ENode(pn) => {
            let en = &expr[e_id];
            if !pn.matches(en) {
                return false;
            }
            pn.children()
                .iter()
                .zip(en.children().iter())
                .all(|(&pc, &ec)| match_pattern(pat, pc, expr, ec, env))
        }
    }
}

fn check_pattern_instantiation(
    pat: &PatternAst<CryptoLang>,
    p_id: Id,
    after: &RecExpr<CryptoLang>,
    a_id: Id,
    before: &RecExpr<CryptoLang>,
    env: &BTreeMap<Var, Id>,
) -> bool {
    match &pat[p_id] {
        ENodeOrVar::Var(v) => {
            let Some(&expected_id) = env.get(v) else {
                return false;
            };
            subtrees_equal(before, expected_id, after, a_id)
        }
        ENodeOrVar::ENode(pn) => {
            let an = &after[a_id];
            if !pn.matches(an) {
                return false;
            }
            pn.children()
                .iter()
                .zip(an.children().iter())
                .all(|(&pc, &ac)| check_pattern_instantiation(pat, pc, after, ac, before, env))
        }
    }
}

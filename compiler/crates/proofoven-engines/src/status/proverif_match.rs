use std::collections::BTreeMap;

use super::proverif_formula::{parse_proverif_formula, PvFormula, PvTerm};
use super::types::{ObligationKind, ParsedAttackWitness, WitnessKind};

/// Normalize ProVerif query strings so `Query not attacker(s_ok[]) is true.` and
/// `Query not event(Never) is true.` map cleanly to emitted obligation identifiers.
pub(super) fn normalize_proverif_query(q: &str) -> String {
    let mut s = q.trim().to_string();
    if let Some(rest) = s.strip_prefix("not ") {
        s = rest.trim().to_string();
    }
    // Strip outer balanced parens if `not (...)`
    if s.starts_with('(') && s.ends_with(')') && has_matching_outer_parens(&s) {
        s = s[1..s.len() - 1].trim().to_string();
    }
    s = s.replace("[]", "");
    s = s.replace("()", "");
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn has_matching_outer_parens(s: &str) -> bool {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i < s.len() - 1 {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn pv_formula_uses_alpha_vars(f: &PvFormula) -> bool {
    match f {
        PvFormula::Implies(..) | PvFormula::Event { .. } => true,
        PvFormula::Or(items) | PvFormula::And(items) => {
            items.iter().any(pv_formula_uses_alpha_vars)
        }
        PvFormula::Not(inner) => pv_formula_uses_alpha_vars(inner),
        PvFormula::Equivalence
        | PvFormula::Attacker(_)
        | PvFormula::Eq(..)
        | PvFormula::Neq(..) => false,
    }
}

fn alpha_normalize_pv_term(term: &PvTerm, var_map: &mut Option<BTreeMap<String, String>>) -> PvTerm {
    match term {
        PvTerm::Ident(v) => {
            if let Some(map) = var_map.as_mut() {
                let next_idx = map.len();
                let canon = map
                    .entry(v.clone())
                    .or_insert_with(|| format!("$v{next_idx}"))
                    .clone();
                PvTerm::Ident(canon)
            } else {
                PvTerm::Ident(v.clone())
            }
        }
        PvTerm::Const(c) => {
            if var_map.is_some() {
                // Inside Event/Implies formulas, keep `ident[]` name constants verbatim
                // so `k1[]` and `k2[]` can never alpha-rename to the same `$v`.
                PvTerm::Const(c.clone())
            } else {
                // In bare `attacker(...)` formulas with no Event/Implies, match ProVerif's
                // `attacker(s[])` output against expected `attacker(s)` while keeping exact names.
                PvTerm::Ident(c.clone())
            }
        }
        PvTerm::Call(name, args) => PvTerm::Call(
            name.clone(),
            args.iter()
                .map(|a| alpha_normalize_pv_term(a, var_map))
                .collect(),
        ),
        PvTerm::Tuple(items) => PvTerm::Tuple(
            items
                .iter()
                .map(|t| alpha_normalize_pv_term(t, var_map))
                .collect(),
        ),
    }
}

fn alpha_normalize_pv_formula_inner(
    f: &PvFormula,
    var_map: &mut Option<BTreeMap<String, String>>,
) -> PvFormula {
    match f {
        PvFormula::Equivalence => PvFormula::Equivalence,
        PvFormula::Implies(lhs, rhs) => PvFormula::Implies(
            Box::new(alpha_normalize_pv_formula_inner(lhs, var_map)),
            Box::new(alpha_normalize_pv_formula_inner(rhs, var_map)),
        ),
        PvFormula::Or(items) => {
            let mut flat = Vec::new();
            for item in items {
                match alpha_normalize_pv_formula_inner(item, var_map) {
                    PvFormula::Or(sub) => flat.extend(sub),
                    other => flat.push(other),
                }
            }
            if flat.len() == 1 {
                if let Some(only) = flat.pop() {
                    return only;
                }
            }
            PvFormula::Or(flat)
        }
        PvFormula::And(items) => {
            let mut flat = Vec::new();
            for item in items {
                match alpha_normalize_pv_formula_inner(item, var_map) {
                    PvFormula::And(sub) => flat.extend(sub),
                    other => flat.push(other),
                }
            }
            if flat.len() == 1 {
                if let Some(only) = flat.pop() {
                    return only;
                }
            }
            PvFormula::And(flat)
        }
        PvFormula::Not(inner) => {
            PvFormula::Not(Box::new(alpha_normalize_pv_formula_inner(inner, var_map)))
        }
        PvFormula::Event {
            injective,
            name,
            args,
        } => PvFormula::Event {
            injective: *injective,
            name: name.clone(),
            args: args
                .iter()
                .map(|a| alpha_normalize_pv_term(a, var_map))
                .collect(),
        },
        PvFormula::Attacker(args) => PvFormula::Attacker(
            args.iter()
                .map(|a| alpha_normalize_pv_term(a, var_map))
                .collect(),
        ),
        PvFormula::Eq(lhs, rhs) => PvFormula::Eq(
            alpha_normalize_pv_term(lhs, var_map),
            alpha_normalize_pv_term(rhs, var_map),
        ),
        PvFormula::Neq(lhs, rhs) => PvFormula::Neq(
            alpha_normalize_pv_term(lhs, var_map),
            alpha_normalize_pv_term(rhs, var_map),
        ),
    }
}

fn alpha_normalize_pv_formula(f: &PvFormula) -> PvFormula {
    let mut var_map = if pv_formula_uses_alpha_vars(f) {
        Some(BTreeMap::new())
    } else {
        None
    };
    alpha_normalize_pv_formula_inner(f, &mut var_map)
}

fn pv_formula_matches_expected(raw: &PvFormula, expected: &PvFormula) -> bool {
    let norm_expected = alpha_normalize_pv_formula(expected);
    if alpha_normalize_pv_formula(raw) == norm_expected {
        return true;
    }
    if !matches!(expected, PvFormula::Implies(..) | PvFormula::Not(..)) {
        if let PvFormula::Not(inner) = raw {
            return alpha_normalize_pv_formula(inner) == norm_expected;
        }
    }
    false
}

pub(super) fn find_matching_proverif_key(
    raw_query: &str,
    remaining_expected: &BTreeMap<String, ObligationKind>,
    expected: &[(String, ObligationKind)],
) -> Option<String> {
    let norm_raw = normalize_proverif_query(raw_query);
    for (label, _) in expected {
        if remaining_expected.contains_key(label)
            && (raw_query == label || norm_raw == normalize_proverif_query(label))
        {
            return Some(label.clone());
        }
    }
    let raw_ast = parse_proverif_formula(raw_query);
    if let Some(ref raw_f) = raw_ast {
        for (label, _) in expected {
            if !remaining_expected.contains_key(label) {
                continue;
            }
            if let Some(label_f) = parse_proverif_formula(label) {
                if pv_formula_matches_expected(raw_f, &label_f) {
                    return Some(label.clone());
                }
            }
        }
    }
    // Fall back to all expected obligations so genuine duplicates hit `seen_keys`.
    for (label, _) in expected {
        if raw_query == label || norm_raw == normalize_proverif_query(label) {
            return Some(label.clone());
        }
    }
    if let Some(ref raw_f) = raw_ast {
        for (label, _) in expected {
            if let Some(label_f) = parse_proverif_formula(label) {
                if pv_formula_matches_expected(raw_f, &label_f) {
                    return Some(label.clone());
                }
            }
        }
    }
    None
}

fn extract_head_event_name(q: &str) -> Option<&str> {
    let pos = q.find("inj-event(").map(|i| i + 10).or_else(|| q.find("event(").map(|i| i + 6))?;
    let rest = &q[pos..];
    let end = rest.find(|c: char| c == '(' || c == ')')?;
    Some(rest[..end].trim())
}

pub(super) fn extract_proverif_trace_section(stdout: &str, raw_query: &str) -> String {
    let norm_target = normalize_proverif_query(raw_query);
    let mut lines = Vec::new();
    let mut block_start = 0usize;
    let all_lines: Vec<&str> = stdout.lines().collect();
    for (i, line) in all_lines.iter().enumerate() {
        let t = line.trim();
        if t.starts_with("-- Query ") {
            block_start = i;
        }
        if t.starts_with("RESULT ") && t.contains(" is false.") {
            let without_prefix = t.trim_start_matches("RESULT ").trim_end_matches(" is false.").trim();
            if normalize_proverif_query(without_prefix) == norm_target {
                let start = block_start;
                for item in &all_lines[start..=i] {
                    lines.push(*item);
                }
                break;
            }
        }
    }
    lines.join("\n")
}

pub(super) fn build_proverif_witness(key: &str, raw_query: &str, excerpt: &str) -> ParsedAttackWitness {
    let trace_lines: Vec<String> = excerpt
        .lines()
        .map(str::trim)
        .filter(|l| {
            l.starts_with("event ")
                || l.starts_with("out(")
                || l.starts_with("in(")
                || l.starts_with("goal reachable:")
                || l.starts_with("The attacker has the message")
        })
        .map(ToOwned::to_owned)
        .collect();

    let attacker_term = excerpt.lines().find_map(|l| {
        let t = l.trim();
        if let Some(rest) = t.strip_prefix("The attacker has the message") {
            return Some(rest.trim().to_string());
        }
        if let Some(idx) = t.find("attacker(") {
            let after = &t[idx + 9..];
            let end = after.find(')')?;
            return Some(after[..end].trim().to_string());
        }
        None
    });

    let kind = if raw_query.contains("Observational equivalence") {
        WitnessKind::EquivalenceDivergence
    } else if raw_query.contains("attacker(") {
        let term = attacker_term.clone().unwrap_or_else(|| key.to_string());
        WitnessKind::Secrecy { term }
    } else if raw_query.contains("==>") {
        let role = extract_head_event_name(raw_query)
            .unwrap_or(key)
            .to_string();
        WitnessKind::Agreement {
            property: key.to_string(),
            role,
            term: attacker_term.clone(),
        }
    } else {
        WitnessKind::Generic
    };

    ParsedAttackWitness {
        engine: "proverif".to_string(),
        property: key.to_string(),
        kind,
        attacker_term,
        trace_lines,
        raw_excerpt: excerpt.to_string(),
    }
}

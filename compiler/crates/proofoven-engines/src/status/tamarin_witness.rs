use super::types::{ParsedAttackWitness, WitnessKind};

/// Parse one Tamarin summary line into `(lemma_name, quantifier, outcome)`.
/// Supports regular lemmas (`all-traces`, `exists-trace`, `diff`),
/// `DiffLemma:  Observational_equivalence : ...` (with optional whitespace before `:`),
/// and `Observational_equivalence ...`.
pub(super) fn parse_tamarin_summary_line(line: &str) -> Option<(String, String, String)> {
    if let Some((prefix, rest)) = line.split_once(':') {
        if prefix.trim() == "DiffLemma" {
            let rest = rest.trim();
            let (lemma_part, outcome) = rest.split_once(':')?;
            let lemma_part = lemma_part.trim();
            let outcome = outcome.trim();
            if lemma_part.is_empty() || outcome.is_empty() {
                return None;
            }
            if let Some(open) = lemma_part.find(" (") {
                let lemma = lemma_part[..open].trim();
                let quant = lemma_part[open + 2..].strip_suffix(')')?.trim();
                if lemma.is_empty()
                    || lemma.contains(' ')
                    || !matches!(quant, "diff" | "all-traces" | "exists-trace")
                {
                    return None;
                }
                return Some((lemma.to_string(), quant.to_string(), outcome.to_string()));
            }
            if lemma_part.contains(' ') {
                return None;
            }
            return Some((
                lemma_part.to_string(),
                "diff".to_string(),
                outcome.to_string(),
            ));
        }
    }
    if let Some(rest) = line.strip_prefix("Observational_equivalence") {
        let rest = rest.trim_start();
        if let Some(outcome) = rest.strip_prefix(':') {
            let outcome = outcome.trim();
            if outcome.is_empty() {
                return None;
            }
            return Some((
                "Observational_equivalence".to_string(),
                "diff".to_string(),
                outcome.to_string(),
            ));
        }
    }
    // `<lemma> (<quant>): <outcome>`
    let open = line.find(" (")?;
    let lemma = line[..open].trim();
    if lemma.is_empty() || lemma.contains(' ') {
        return None;
    }
    let after_open = &line[open + 2..];
    let close = after_open.find("):")?;
    let quant = after_open[..close].trim();
    if quant != "all-traces" && quant != "exists-trace" && quant != "diff" {
        return None;
    }
    let outcome = after_open[close + 2..].trim();
    if outcome.is_empty() {
        return None;
    }
    Some((lemma.to_string(), quant.to_string(), outcome.to_string()))
}

pub(super) fn extract_tamarin_lemma_section(stdout: &str, lemma: &str) -> String {
    let header_a = format!("lemma {lemma}:");
    let header_b = format!("diffLemma {lemma}:");
    let mut capturing = false;
    let mut lines = Vec::new();
    for line in stdout.lines() {
        let t = line.trim();
        if t.starts_with(&header_a) || t.starts_with(&header_b) {
            capturing = true;
            lines.push(line);
            continue;
        }
        if capturing {
            if t.starts_with("lemma ")
                || t.starts_with("diffLemma ")
                || t.starts_with("/* All wellformedness")
                || t.starts_with("end")
                || t == "summary of summaries:"
            {
                break;
            }
            lines.push(line);
            if lines.len() >= 120 {
                break;
            }
        }
    }
    lines.join("\n")
}

pub(super) fn build_tamarin_witness(
    lemma: &str,
    quant: &str,
    is_equiv: bool,
    excerpt: &str,
) -> ParsedAttackWitness {
    let trace_lines: Vec<String> = excerpt
        .lines()
        .map(str::trim)
        .filter(|l| {
            l.starts_with("solve(")
                || l.starts_with("case ")
                || l.starts_with("SOLVED")
                || l.starts_with("by ")
        })
        .map(ToOwned::to_owned)
        .collect();

    let attacker_term = excerpt.lines().find_map(|l| {
        let t = l.trim();
        if let Some(idx) = t.find("!KU(") {
            let after = &t[idx + 4..];
            let end = after.find(')')?;
            return Some(after[..end].trim().to_string());
        }
        None
    });

    let kind = if is_equiv || quant == "diff" || lemma == "Observational_equivalence" {
        WitnessKind::EquivalenceDivergence
    } else if lemma.starts_with("keystream_unique") {
        WitnessKind::KeystreamReuse {
            key: "derived_key".to_string(),
            nonce: "pn".to_string(),
        }
    } else if lemma.starts_with("sec_") {
        let term = lemma.trim_start_matches("sec_").to_string();
        WitnessKind::Secrecy { term }
    } else if lemma.starts_with("inj_agree") || lemma.starts_with("agree_") {
        WitnessKind::Agreement {
            property: lemma.to_string(),
            role: lemma.to_string(),
            term: attacker_term.clone(),
        }
    } else {
        WitnessKind::Generic
    };

    ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: lemma.to_string(),
        kind,
        attacker_term,
        trace_lines,
        raw_excerpt: excerpt.to_string(),
    }
}

use super::bounds::is_valid_ident;
use super::clauses::{parse_paren_clause, parse_top_level_word, WordKind};
use super::lexer::{split_top_level_commas, tokenize_top_level, TopToken};
use super::model::{
    AdversaryClass, IdealizedModel, ParsedThreat, ThreatAdaptivity, ThreatMode, ThreatParseError,
    ThreatThreshold,
};
use super::modes::parse_parameterized_mode;
use super::suggest::IDEALIZED_MODEL_NAMES;

/// Parse and validate a `threat` clause string into a structured [`ParsedThreat`].
pub fn parse_structured_threat(raw: &str) -> Result<ParsedThreat, ThreatParseError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(ThreatParseError::new(
            "threat clause cannot be empty; specify a corruption mode, adversary class, or idealized model",
        ));
    }

    let tokens = tokenize_top_level(trimmed)?;
    let mut parsed = ParsedThreat {
        corruption_modes: Vec::new(),
        adaptivity: None,
        adversary_class: None,
        threshold: None,
        mobile_threshold: None,
        models: Vec::new(),
        label: None,
        raw: trimmed.to_string(),
    };

    let mut in_models = false;
    let mut expect_model_after_comma = false;
    let mut has_substantive = false;
    let mut has_phrase_token = false;
    let mut saw_in = false;
    let mut i = 0usize;

    while i < tokens.len() {
        match &tokens[i] {
            TopToken::Label(text) => {
                if expect_model_after_comma {
                    return Err(ThreatParseError::new(
                        "expected idealized model (ROM(...), QROM(...), AGM(...), or GGM(...)) after ','",
                    ));
                }
                if parsed.label.is_some() {
                    return Err(ThreatParseError::new(
                        "duplicate 'label \"...\"' clause in threat specification",
                    ));
                }
                parsed.label = Some(text.clone());
                has_substantive = true;
            }
            TopToken::Comma => {
                if !in_models || parsed.models.is_empty() || expect_model_after_comma {
                    return Err(ThreatParseError::new(
                        "unexpected ',' in threat clause; commas at top level are only valid between idealized models after 'in'",
                    ));
                }
                expect_model_after_comma = true;
            }
            TopToken::Word(w) if w.eq_ignore_ascii_case("in") => {
                if saw_in {
                    return Err(ThreatParseError::new(
                        "duplicate 'in' idealized-model clause in threat specification",
                    ));
                }
                saw_in = true;
                in_models = true;
                expect_model_after_comma = false;
            }
            TopToken::Call { name, inner } if in_models => {
                let model = parse_idealized_model_call(name, inner)?;
                parsed.models.push(model);
                has_substantive = true;
                expect_model_after_comma = false;
            }
            TopToken::Word(w) if in_models => {
                if IDEALIZED_MODEL_NAMES.contains(&w.as_str()) {
                    return Err(ThreatParseError {
                        message: format!(
                            "idealized model '{w}' requires a non-empty parenthesized argument (e.g. '{w}(H)')"
                        ),
                        bad_token: Some(w.clone()),
                        suggestion: Some(format!("{w}(H)")),
                    });
                }
                if IDEALIZED_MODEL_NAMES
                    .iter()
                    .any(|m| m.eq_ignore_ascii_case(w))
                {
                    let upper = w.to_ascii_uppercase();
                    return Err(ThreatParseError {
                        message: format!(
                            "idealized model '{w}' must be uppercase with a parenthesized argument (did you mean '{upper}(H)'?)"
                        ),
                        bad_token: Some(w.clone()),
                        suggestion: Some(format!("{upper}(H)")),
                    });
                }
                return Err(ThreatParseError::unknown_token(
                    w,
                    IDEALIZED_MODEL_NAMES,
                    "idealized model",
                ));
            }
            TopToken::Paren(inner) if in_models => {
                return Err(ThreatParseError::new(format!(
                    "unexpected parenthesized clause '({inner})' after 'in'; expected ROM(...), QROM(...), AGM(...), or GGM(...)"
                )));
            }
            TopToken::Call { name, inner } => {
                parse_parameterized_mode(name, inner, &mut parsed)?;
                has_substantive = true;
            }
            TopToken::Paren(inner) => {
                parse_paren_clause(inner, &mut parsed)?;
                has_substantive = true;
            }
            TopToken::Word(word) => {
                let kind = parse_top_level_word(word, &mut parsed)?;
                match kind {
                    WordKind::Substantive => has_substantive = true,
                    WordKind::Phrase => has_phrase_token = true,
                }
            }
        }
        i += 1;
    }

    if saw_in && (parsed.models.is_empty() || expect_model_after_comma) {
        return Err(ThreatParseError::new(
            "expected idealized model (ROM(...), QROM(...), AGM(...), or GGM(...)) after 'in'",
        ));
    }

    if !has_substantive {
        if has_phrase_token {
            return Err(ThreatParseError::new(format!(
                "threat clause '{trimmed}' contains only phrase words without a corruption mode, adversary class, or model"
            )));
        }
        return Err(ThreatParseError::new(
            "threat clause contains no recognized threat specification",
        ));
    }

    check_contradictions(&parsed)?;
    Ok(parsed)
}

fn parse_idealized_model_call(
    name: &str,
    inner: &str,
) -> Result<(IdealizedModel, String), ThreatParseError> {
    let model = match name {
        "ROM" => IdealizedModel::Rom,
        "QROM" => IdealizedModel::Qrom,
        "AGM" => IdealizedModel::Agm,
        "GGM" => IdealizedModel::Ggm,
        _ => {
            return Err(ThreatParseError::unknown_token(
                name,
                IDEALIZED_MODEL_NAMES,
                "idealized model",
            ));
        }
    };

    let arg = inner.trim();
    if arg.is_empty() {
        return Err(ThreatParseError {
            message: format!(
                "idealized model '{name}(...)' requires a non-empty argument (e.g. '{name}(H)')"
            ),
            bad_token: Some(format!("{name}()")),
            suggestion: Some(format!("{name}(H)")),
        });
    }

    // Validate comma-separated arguments inside the model call.
    for part in split_top_level_commas(arg) {
        let p = part.trim();
        if p.is_empty() {
            return Err(ThreatParseError::new(format!(
                "empty argument in idealized model '{name}({arg})'"
            )));
        }
        let valid_quoted = p.len() >= 2 && p.starts_with('"') && p.ends_with('"');
        let valid_path = p.split('.').all(is_valid_ident);
        if !valid_quoted && !valid_path {
            return Err(ThreatParseError {
                message: format!(
                    "invalid argument '{p}' in idealized model '{name}({arg})'; expected an oracle/group identifier"
                ),
                bad_token: Some(p.to_string()),
                suggestion: None,
            });
        }
    }

    Ok((model, arg.to_string()))
}

pub(super) fn add_mode(parsed: &mut ParsedThreat, mode: ThreatMode) {
    if !parsed.corruption_modes.contains(&mode) {
        parsed.corruption_modes.push(mode);
    }
}

pub(super) fn set_adaptivity(
    parsed: &mut ParsedThreat,
    adaptivity: ThreatAdaptivity,
) -> Result<(), ThreatParseError> {
    match (parsed.adaptivity, adaptivity) {
        (None, a) => {
            parsed.adaptivity = Some(a);
            Ok(())
        }
        (Some(prev), next) if prev == next => Ok(()),
        // `adaptive` + `mobile` refines adaptivity to proactive `Mobile`.
        (Some(ThreatAdaptivity::Adaptive), ThreatAdaptivity::Mobile)
        | (Some(ThreatAdaptivity::Mobile), ThreatAdaptivity::Adaptive) => {
            parsed.adaptivity = Some(ThreatAdaptivity::Mobile);
            Ok(())
        }
        (Some(prev), next) => Err(ThreatParseError {
            message: format!(
                "contradictory threat adaptivity: cannot combine '{}' with '{}'",
                prev.as_str(),
                next.as_str()
            ),
            bad_token: Some(next.as_str().to_string()),
            suggestion: None,
        }),
    }
}

pub(super) fn set_adversary_class(
    parsed: &mut ParsedThreat,
    cls: AdversaryClass,
) -> Result<(), ThreatParseError> {
    match parsed.adversary_class {
        None => {
            parsed.adversary_class = Some(cls);
            Ok(())
        }
        Some(prev) if prev == cls => Ok(()),
        Some(prev) => Err(ThreatParseError {
            message: format!(
                "contradictory adversary class: cannot combine '{}' with '{}'",
                prev.as_str(),
                cls.as_str()
            ),
            bad_token: Some(cls.as_str().to_string()),
            suggestion: None,
        }),
    }
}

fn fmt_threshold(t: &ThreatThreshold) -> String {
    match t {
        ThreatThreshold::Concrete { corrupt, total } => format!("{corrupt}-of-{total}"),
        ThreatThreshold::Symbolic { corrupt, total } => format!("{corrupt}-of-{total}"),
        ThreatThreshold::Inequality { lhs, op, rhs } => format!("{lhs} {op} {rhs}"),
    }
}

pub(super) fn set_threshold(
    parsed: &mut ParsedThreat,
    thresh: ThreatThreshold,
) -> Result<(), ThreatParseError> {
    match &parsed.threshold {
        None => {
            parsed.threshold = Some(thresh);
            Ok(())
        }
        Some(prev) if prev == &thresh => Ok(()),
        Some(prev) => Err(ThreatParseError::new(format!(
            "contradictory threat thresholds: cannot combine '{}' with '{}'",
            fmt_threshold(prev),
            fmt_threshold(&thresh)
        ))),
    }
}

pub(super) fn set_mobile_threshold(
    parsed: &mut ParsedThreat,
    k: usize,
) -> Result<(), ThreatParseError> {
    match parsed.mobile_threshold {
        None => {
            parsed.mobile_threshold = Some(k);
            Ok(())
        }
        Some(prev) if prev == k => Ok(()),
        Some(prev) => Err(ThreatParseError::new(format!(
            "contradictory Mobile thresholds: cannot combine '{prev}' with '{k}'"
        ))),
    }
}

fn check_contradictions(parsed: &ParsedThreat) -> Result<(), ThreatParseError> {
    let has = |m: ThreatMode| parsed.corruption_modes.contains(&m);

    if has(ThreatMode::SemiHonest) {
        if has(ThreatMode::Malicious) {
            return Err(ThreatParseError::new(
                "contradictory threat modes: cannot combine 'semi-honest'/'passive' with 'malicious'/'active'",
            ));
        }
        if has(ThreatMode::Byzantine) {
            return Err(ThreatParseError::new(
                "contradictory threat modes: cannot combine 'semi-honest'/'passive' with 'byzantine'",
            ));
        }
        if has(ThreatMode::Covert) {
            return Err(ThreatParseError::new(
                "contradictory threat modes: cannot combine 'semi-honest'/'passive' with 'covert'",
            ));
        }
    }

    if has(ThreatMode::Covert) && (has(ThreatMode::Malicious) || has(ThreatMode::Byzantine)) {
        return Err(ThreatParseError::new(
            "contradictory threat modes: cannot combine 'covert' with 'malicious'/'byzantine'",
        ));
    }

    if has(ThreatMode::Concurrent) && has(ThreatMode::Sequential) {
        return Err(ThreatParseError::new(
            "contradictory threat modes: cannot combine 'concurrent' with 'sequential'",
        ));
    }

    if has(ThreatMode::Classical)
        && (has(ThreatMode::Quantum) || parsed.adversary_class == Some(AdversaryClass::Qpt))
    {
        return Err(ThreatParseError::new(
            "contradictory threat modes: cannot combine 'classical' with 'quantum'/'QPT'",
        ));
    }

    Ok(())
}

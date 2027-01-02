use super::bounds::{
    is_valid_ident, is_valid_param_scalar, parse_adversary_class, parse_nonneg_usize, parse_t_of_n,
};
use super::lexer::split_top_level_commas;
use super::model::{ParsedThreat, ThreatAdaptivity, ThreatMode, ThreatParseError};
use super::parser::{
    add_mode, set_adaptivity, set_adversary_class, set_mobile_threshold, set_threshold,
};
use super::suggest::SUGGESTION_VOCAB;

pub(super) fn parse_parameterized_mode(
    name: &str,
    inner: &str,
    parsed: &mut ParsedThreat,
) -> Result<(), ThreatParseError> {
    let lower = name.to_ascii_lowercase();
    let trimmed_inner = inner.trim();

    if matches!(name, "ROM" | "QROM" | "AGM" | "GGM") {
        return Err(ThreatParseError {
            message: format!(
                "idealized model '{name}({trimmed_inner})' must be preceded by 'in' (e.g. 'in {name}({trimmed_inner})')"
            ),
            bad_token: Some(name.to_string()),
            suggestion: Some(format!("in {name}({trimmed_inner})")),
        });
    }

    match lower.as_str() {
        "mobile" => {
            add_mode(parsed, ThreatMode::Mobile);
            set_adaptivity(parsed, ThreatAdaptivity::Mobile)?;
            if trimmed_inner.is_empty() {
                return Err(ThreatParseError {
                    message: "empty parameter list in 'Mobile()'; omit parentheses or specify a threshold (e.g. 'Mobile(threshold: 1)')".to_string(),
                    bad_token: Some("Mobile()".to_string()),
                    suggestion: Some("Mobile(threshold: 1)".to_string()),
                });
            }
            for part in split_top_level_commas(trimmed_inner) {
                let p = part.trim();
                if p.is_empty() {
                    return Err(ThreatParseError::new(
                        "empty argument in 'Mobile(...)' clause",
                    ));
                }
                if let Some(sep) = p.find([':', '=']) {
                    let key = p[..sep].trim();
                    let val = p[sep + 1..].trim();
                    if !matches!(key.to_ascii_lowercase().as_str(), "threshold" | "t") {
                        return Err(ThreatParseError::unknown_token(
                            key,
                            &["threshold", "t"],
                            "Mobile parameter",
                        ));
                    }
                    if val.is_empty() {
                        return Err(ThreatParseError::new(
                            "missing value after 'threshold:' in Mobile(...)",
                        ));
                    }
                    if let Some(k) = parse_nonneg_usize(val) {
                        set_mobile_threshold(parsed, k)?;
                    } else if is_valid_ident(val) {
                        // Symbolic threshold like `Mobile(threshold: t)`
                    } else {
                        return Err(ThreatParseError {
                            message: format!(
                                "invalid Mobile threshold '{val}'; expected a non-negative integer or identifier"
                            ),
                            bad_token: Some(val.to_string()),
                            suggestion: None,
                        });
                    }
                } else if let Some(cls) = parse_adversary_class(p) {
                    set_adversary_class(parsed, cls)?;
                } else if let Some(k) = parse_nonneg_usize(p) {
                    set_mobile_threshold(parsed, k)?;
                } else if let Some(thresh) = parse_t_of_n(p)? {
                    set_threshold(parsed, thresh)?;
                } else if is_valid_ident(p) {
                    // Symbolic threshold like `Mobile(t)`
                } else {
                    return Err(ThreatParseError {
                        message: format!(
                            "invalid argument '{p}' in Mobile(...); expected 'threshold: <k>', integer, or identifier"
                        ),
                        bad_token: Some(p.to_string()),
                        suggestion: None,
                    });
                }
            }
            Ok(())
        }
        "covert" => {
            add_mode(parsed, ThreatMode::Covert);
            if trimmed_inner.is_empty() {
                return Err(ThreatParseError {
                    message: "empty parameter list in 'Covert()'; specify a deterrence parameter (e.g. 'Covert(eps)')".to_string(),
                    bad_token: Some("Covert()".to_string()),
                    suggestion: Some("Covert(eps)".to_string()),
                });
            }
            for part in split_top_level_commas(trimmed_inner) {
                let p = part.trim();
                if p.is_empty() {
                    return Err(ThreatParseError::new(
                        "empty argument in 'Covert(...)' clause",
                    ));
                }
                if let Some(sep) = p.find([':', '=']) {
                    let key = p[..sep].trim();
                    let val = p[sep + 1..].trim();
                    if !matches!(
                        key.to_ascii_lowercase().as_str(),
                        "eps" | "epsilon" | "deterrence" | "threshold" | "t"
                    ) {
                        return Err(ThreatParseError::unknown_token(
                            key,
                            &["eps", "epsilon", "deterrence", "threshold"],
                            "Covert parameter",
                        ));
                    }
                    if !is_valid_param_scalar(val) {
                        return Err(ThreatParseError {
                            message: format!("invalid Covert parameter value '{val}'"),
                            bad_token: Some(val.to_string()),
                            suggestion: None,
                        });
                    }
                } else if let Some(cls) = parse_adversary_class(p) {
                    set_adversary_class(parsed, cls)?;
                } else if is_valid_param_scalar(p) {
                    // e.g. `Covert(eps)` or `Covert(1/2)`
                } else {
                    return Err(ThreatParseError {
                        message: format!("invalid argument '{p}' in Covert(...)"),
                        bad_token: Some(p.to_string()),
                        suggestion: None,
                    });
                }
            }
            Ok(())
        }
        "adaptive" => {
            set_adaptivity(parsed, ThreatAdaptivity::Adaptive)?;
            if trimmed_inner.is_empty() {
                return Err(ThreatParseError {
                    message: "empty parameter list in 'Adaptive()'; omit parentheses or specify a threshold (e.g. 'Adaptive(t)')".to_string(),
                    bad_token: Some("Adaptive()".to_string()),
                    suggestion: Some("Adaptive(t)".to_string()),
                });
            }
            for part in split_top_level_commas(trimmed_inner) {
                let p = part.trim();
                if p.is_empty() {
                    return Err(ThreatParseError::new(
                        "empty argument in 'Adaptive(...)' clause",
                    ));
                }
                if let Some(sep) = p.find([':', '=']) {
                    let key = p[..sep].trim();
                    let val = p[sep + 1..].trim();
                    if !matches!(key.to_ascii_lowercase().as_str(), "threshold" | "t") {
                        return Err(ThreatParseError::unknown_token(
                            key,
                            &["threshold", "t"],
                            "Adaptive parameter",
                        ));
                    }
                    if parse_nonneg_usize(val).is_none() && !is_valid_ident(val) {
                        return Err(ThreatParseError {
                            message: format!("invalid Adaptive threshold '{val}'"),
                            bad_token: Some(val.to_string()),
                            suggestion: None,
                        });
                    }
                } else if let Some(cls) = parse_adversary_class(p) {
                    set_adversary_class(parsed, cls)?;
                } else if let Some(thresh) = parse_t_of_n(p)? {
                    set_threshold(parsed, thresh)?;
                } else if parse_nonneg_usize(p).is_some() || is_valid_ident(p) {
                    // e.g. `Adaptive(t)` or `Adaptive(2)`
                } else {
                    return Err(ThreatParseError {
                        message: format!("invalid argument '{p}' in Adaptive(...)"),
                        bad_token: Some(p.to_string()),
                        suggestion: None,
                    });
                }
            }
            Ok(())
        }
        _ => Err(ThreatParseError::unknown_token(
            name,
            SUGGESTION_VOCAB,
            "mode or model",
        )),
    }
}

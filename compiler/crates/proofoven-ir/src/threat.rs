//! Structured threat model grammar and validator (Spec 14 PRO-01, PRF-09; Spec 15 F5, F6).
//!
//! Parses and validates `threat` clauses on `protocol`, `theorem`, and `lemma` declarations
//! against a closed cryptographic vocabulary covering corruption modes, adaptivity,
//! adversary classes, corruption thresholds, idealized oracle/group models, and explicit
//! quoted `label "..."` annotations. Unrecognized, misspelled, malformed, or contradictory
//! clauses are rejected with actionable did-you-mean suggestions (`E_THREAT_INVALID`).

use serde::{Deserialize, Serialize};
use std::fmt;

/// Corruption, attack, or adversarial capability mode in a structured `threat` clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThreatMode {
    SemiHonest,
    Malicious,
    Covert,
    Byzantine,
    Mobile,
    Concurrent,
    Sequential,
    DepthBoundedParallel,
    QueryBounded,
    DeviceIndependent,
    ChosenPlaintext,
    ChosenCiphertext,
    ChosenMessage,
    Quantum,
    Classical,
    Algebraic,
    Soundness,
}

impl ThreatMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SemiHonest => "semi-honest",
            Self::Malicious => "malicious",
            Self::Covert => "covert",
            Self::Byzantine => "byzantine",
            Self::Mobile => "mobile",
            Self::Concurrent => "concurrent",
            Self::Sequential => "sequential",
            Self::DepthBoundedParallel => "depth_bounded_parallel",
            Self::QueryBounded => "query-bounded",
            Self::DeviceIndependent => "device-independent",
            Self::ChosenPlaintext => "chosen-plaintext",
            Self::ChosenCiphertext => "chosen-ciphertext",
            Self::ChosenMessage => "chosen-message",
            Self::Quantum => "quantum",
            Self::Classical => "classical",
            Self::Algebraic => "algebraic",
            Self::Soundness => "soundness",
        }
    }
}

impl fmt::Display for ThreatMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Corruption adaptivity schedule.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThreatAdaptivity {
    Static,
    Adaptive,
    Mobile,
}

impl ThreatAdaptivity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Static => "static",
            Self::Adaptive => "adaptive",
            Self::Mobile => "mobile",
        }
    }
}

impl fmt::Display for ThreatAdaptivity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Computational complexity class of the adversary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AdversaryClass {
    Ppt,
    Qpt,
    Unbounded,
}

impl AdversaryClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Ppt => "PPT",
            Self::Qpt => "QPT",
            Self::Unbounded => "unbounded",
        }
    }
}

impl fmt::Display for AdversaryClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Corruption or resource threshold parsed from a parenthesized threat clause.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ThreatThreshold {
    Concrete { corrupt: usize, total: usize },
    Symbolic { corrupt: String, total: String },
    Inequality { lhs: String, op: String, rhs: String },
}

/// Idealized oracle or algebraic/generic group model introduced by `in <Model>(<arg>)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum IdealizedModel {
    Rom,
    Qrom,
    Agm,
    Ggm,
}

impl IdealizedModel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rom => "ROM",
            Self::Qrom => "QROM",
            Self::Agm => "AGM",
            Self::Ggm => "GGM",
        }
    }
}

impl fmt::Display for IdealizedModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical structured representation of a validated `threat` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedThreat {
    pub corruption_modes: Vec<ThreatMode>,
    pub adaptivity: Option<ThreatAdaptivity>,
    pub adversary_class: Option<AdversaryClass>,
    pub threshold: Option<ThreatThreshold>,
    pub mobile_threshold: Option<usize>,
    pub models: Vec<(IdealizedModel, String)>,
    pub label: Option<String>,
    pub raw: String,
}

/// Structured error produced when a `threat` clause fails grammar or consistency validation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThreatParseError {
    pub message: String,
    pub bad_token: Option<String>,
    pub suggestion: Option<String>,
}

impl ThreatParseError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            bad_token: None,
            suggestion: None,
        }
    }

    fn unknown_token(token: &str, candidates: &[&str], context: &str) -> Self {
        let suggestion = did_you_mean(token, candidates);
        let message = match &suggestion {
            Some(sug) => format!(
                "unrecognized threat {context} '{token}' (did you mean '{sug}'?)"
            ),
            None => format!("unrecognized threat {context} '{token}'"),
        };
        Self {
            message,
            bad_token: Some(token.to_string()),
            suggestion,
        }
    }
}

impl fmt::Display for ThreatParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for ThreatParseError {}

const IDEALIZED_MODEL_NAMES: &[&str] = &["ROM", "QROM", "AGM", "GGM"];

const SUGGESTION_VOCAB: &[&str] = &[
    "semi-honest",
    "honest-but-curious",
    "passive",
    "malicious",
    "active",
    "active_mitm",
    "covert",
    "byzantine",
    "mobile",
    "static",
    "adaptive",
    "concurrent",
    "concurrent_ros",
    "sequential",
    "unbounded",
    "depth_bounded_parallel",
    "query-bounded",
    "device-independent",
    "chosen-plaintext",
    "chosen-ciphertext",
    "chosen-message",
    "IND-EAV",
    "CPA",
    "CCA",
    "CCA2",
    "quantum",
    "classical",
    "algebraic",
    "soundness",
    "pirate",
    "splitter",
    "counterfeiter",
    "eavesdropper",
    "adversary",
    "prover",
    "evaluator",
    "forger",
    "distinguisher",
    "coalition",
    "colluding",
    "decryptors",
    "network",
    "storage",
    "server",
    "intercept-resend",
    "PPT",
    "QPT",
    "Mobile",
    "Covert",
    "Adaptive",
    "ROM",
    "QROM",
    "AGM",
    "GGM",
    "label",
];

const PAREN_SUGGESTION_VOCAB: &[&str] = &[
    "PPT",
    "QPT",
    "unbounded",
    "CPA",
    "CCA",
    "CCA2",
    "IND-CPA",
    "IND-CCA",
    "IND-CCA2",
    "IND-EAV",
    "EUF-CMA",
    "malicious",
    "semi-honest",
    "passive",
    "active",
    "covert",
    "byzantine",
    "static",
    "adaptive",
    "mobile",
    "quantum",
    "classical",
    "algebraic",
    "soundness",
    "concurrent",
    "sequential",
];

#[derive(Debug, Clone, PartialEq, Eq)]
enum TopToken {
    Word(String),
    Call { name: String, inner: String },
    Paren(String),
    Label(String),
    Comma,
}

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
            tok if in_models => {
                match tok {
                    TopToken::Call { name, inner } => {
                        let model = parse_idealized_model_call(name, inner)?;
                        parsed.models.push(model);
                        has_substantive = true;
                        expect_model_after_comma = false;
                    }
                    TopToken::Word(w) => {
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
                    TopToken::Paren(inner) => {
                        return Err(ThreatParseError::new(format!(
                            "unexpected parenthesized clause '({inner})' after 'in'; expected ROM(...), QROM(...), AGM(...), or GGM(...)"
                        )));
                    }
                    TopToken::Label(_) | TopToken::Comma => unreachable!(),
                }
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WordKind {
    Substantive,
    Phrase,
}

fn tokenize_top_level(input: &str) -> Result<Vec<TopToken>, ThreatParseError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < len {
        // Skip ASCII whitespace.
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }

        if bytes[i] == b',' {
            tokens.push(TopToken::Comma);
            i += 1;
            continue;
        }

        if bytes[i] == b'(' {
            let (inner, next) = read_balanced_parens(input, i)?;
            tokens.push(TopToken::Paren(inner.to_string()));
            i = next;
            continue;
        }

        if bytes[i] == b')' {
            return Err(ThreatParseError::new("unmatched ')' in threat clause"));
        }

        if bytes[i] == b'"' {
            return Err(ThreatParseError::new(
                "unexpected quoted string in threat clause; prefix free-form labels with 'label \"...\"'",
            ));
        }

        if is_word_char(bytes[i]) {
            let start = i;
            while i < len && is_word_char(bytes[i]) {
                i += 1;
            }
            let word = &input[start..i];

            // Handle `label "..."` explicit free-form label.
            if word.eq_ignore_ascii_case("label") {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j >= len || bytes[j] != b'"' {
                    return Err(ThreatParseError {
                        message: "expected quoted string after 'label' (e.g. label \"custom note\")"
                            .to_string(),
                        bad_token: Some("label".to_string()),
                        suggestion: Some("label \"...\"".to_string()),
                    });
                }
                let (s, next) = read_quoted_string(input, j)?;
                tokens.push(TopToken::Label(s));
                i = next;
                continue;
            }

            // Handle `<Name>(...)` call syntax (allowing whitespace ONLY for known idealized model
            // names if directly attached, or immediately attached `(` for any call).
            if i < len && bytes[i] == b'(' {
                let (inner, next) = read_balanced_parens(input, i)?;
                tokens.push(TopToken::Call {
                    name: word.to_string(),
                    inner: inner.to_string(),
                });
                i = next;
                continue;
            }

            tokens.push(TopToken::Word(word.to_string()));
            continue;
        }

        // Unexpected character at top level.
        let ch = input[i..].chars().next().unwrap_or('?');
        return Err(ThreatParseError {
            message: format!("unexpected character '{ch}' in threat clause"),
            bad_token: Some(ch.to_string()),
            suggestion: None,
        });
    }

    Ok(tokens)
}

fn is_word_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn read_balanced_parens(input: &str, open_idx: usize) -> Result<(&str, usize), ThreatParseError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    debug_assert_eq!(bytes[open_idx], b'(');
    let mut depth = 1usize;
    let mut j = open_idx + 1;
    let mut in_quotes = false;
    while j < len && depth > 0 {
        let b = bytes[j];
        if in_quotes {
            if b == b'\\' && j + 1 < len {
                j += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            j += 1;
            continue;
        }
        match b {
            b'"' => {
                in_quotes = true;
                j += 1;
            }
            b'(' => {
                depth += 1;
                j += 1;
            }
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Ok((&input[open_idx + 1..j], j + 1));
                }
                j += 1;
            }
            _ => j += 1,
        }
    }
    Err(ThreatParseError::new(
        "unclosed '(' in threat clause",
    ))
}

fn read_quoted_string(input: &str, open_idx: usize) -> Result<(String, usize), ThreatParseError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    debug_assert_eq!(bytes[open_idx], b'"');
    let mut out = String::new();
    let mut i = open_idx + 1;
    while i < len {
        let b = bytes[i];
        if b == b'\\' {
            if i + 1 >= len {
                return Err(ThreatParseError::new(
                    "unterminated escape sequence in threat label",
                ));
            }
            let esc = bytes[i + 1];
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'n' => out.push('\n'),
                b't' => out.push('\t'),
                other => out.push(other as char),
            }
            i += 2;
            continue;
        }
        if b == b'"' {
            return Ok((out, i + 1));
        }
        let Some(ch) = input[i..].chars().next() else {
            break;
        };
        out.push(ch);
        i += ch.len_utf8();
    }
    Err(ThreatParseError::new(
        "unterminated quoted string in threat label",
    ))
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

fn parse_parameterized_mode(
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
                        parsed.mobile_threshold = Some(k);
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
                    parsed.mobile_threshold = Some(k);
                } else if let Some(thresh) = parse_t_of_n(p)? {
                    parsed.threshold = Some(thresh);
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
                    parsed.threshold = Some(thresh);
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

fn parse_top_level_word(
    word: &str,
    parsed: &mut ParsedThreat,
) -> Result<WordKind, ThreatParseError> {
    if let Some(cls) = parse_adversary_class(word) {
        set_adversary_class(parsed, cls)?;
        return Ok(WordKind::Substantive);
    }

    let lower = word.to_ascii_lowercase();
    match lower.as_str() {
        // Adaptivity
        "static" => {
            set_adaptivity(parsed, ThreatAdaptivity::Static)?;
            return Ok(WordKind::Substantive);
        }
        "adaptive" => {
            set_adaptivity(parsed, ThreatAdaptivity::Adaptive)?;
            return Ok(WordKind::Substantive);
        }
        // Corruption / attack modes
        "semi-honest" | "semi_honest" | "semihonest" | "honest-but-curious" | "passive" => {
            add_mode(parsed, ThreatMode::SemiHonest);
            return Ok(WordKind::Substantive);
        }
        "malicious" | "active" | "active_mitm" | "active-mitm" => {
            add_mode(parsed, ThreatMode::Malicious);
            return Ok(WordKind::Substantive);
        }
        "covert" => {
            add_mode(parsed, ThreatMode::Covert);
            return Ok(WordKind::Substantive);
        }
        "byzantine" => {
            add_mode(parsed, ThreatMode::Byzantine);
            return Ok(WordKind::Substantive);
        }
        "mobile" => {
            add_mode(parsed, ThreatMode::Mobile);
            set_adaptivity(parsed, ThreatAdaptivity::Mobile)?;
            return Ok(WordKind::Substantive);
        }
        "concurrent" | "concurrent_ros" | "concurrent-ros" => {
            add_mode(parsed, ThreatMode::Concurrent);
            return Ok(WordKind::Substantive);
        }
        "sequential" | "single_session" | "single-session" => {
            add_mode(parsed, ThreatMode::Sequential);
            return Ok(WordKind::Substantive);
        }
        "depth_bounded_parallel" | "depth-bounded-parallel" => {
            add_mode(parsed, ThreatMode::DepthBoundedParallel);
            return Ok(WordKind::Substantive);
        }
        "query-bounded" | "query_bounded" => {
            add_mode(parsed, ThreatMode::QueryBounded);
            return Ok(WordKind::Substantive);
        }
        "device-independent" | "device_independent" => {
            add_mode(parsed, ThreatMode::DeviceIndependent);
            return Ok(WordKind::Substantive);
        }
        "chosen-plaintext" | "chosen_plaintext" | "cpa" | "ind-eav" | "ind-cpa" => {
            add_mode(parsed, ThreatMode::ChosenPlaintext);
            return Ok(WordKind::Substantive);
        }
        "chosen-ciphertext" | "chosen_ciphertext" | "cca" | "cca2" | "ind-cca" | "ind-cca2" => {
            add_mode(parsed, ThreatMode::ChosenCiphertext);
            return Ok(WordKind::Substantive);
        }
        "chosen-message" | "chosen_message" | "cma" | "euf-cma" => {
            add_mode(parsed, ThreatMode::ChosenMessage);
            return Ok(WordKind::Substantive);
        }
        "quantum" | "intercept-resend" | "intercept_resend" => {
            add_mode(parsed, ThreatMode::Quantum);
            return Ok(WordKind::Substantive);
        }
        "classical" => {
            add_mode(parsed, ThreatMode::Classical);
            return Ok(WordKind::Substantive);
        }
        "algebraic" => {
            add_mode(parsed, ThreatMode::Algebraic);
            return Ok(WordKind::Substantive);
        }
        "soundness" => {
            add_mode(parsed, ThreatMode::Soundness);
            return Ok(WordKind::Substantive);
        }
        // Valid descriptive adversary role / domain nouns
        "adversary" | "eavesdropper" | "distinguisher" | "forger" | "prover" | "evaluator"
        | "pirate" | "splitter" | "counterfeiter" | "coalition" | "colluding" | "decryptors"
        | "network" | "storage" | "server" => {
            return Ok(WordKind::Substantive);
        }
        // Soundness phrase words (`soundness adversary for false statement`)
        "for" | "false" | "statement" => {
            return Ok(WordKind::Phrase);
        }
        _ => {}
    }

    // Bare idealized model name without `in` or `(...)`.
    if IDEALIZED_MODEL_NAMES.contains(&word) {
        return Err(ThreatParseError {
            message: format!(
                "idealized model '{word}' must appear as 'in {word}(<oracle>)' with a non-empty argument"
            ),
            bad_token: Some(word.to_string()),
            suggestion: Some(format!("in {word}(H)")),
        });
    }

    // Top-level `<t>-of-<n>` threshold ratio (e.g. `malicious 1-of-2 PPT`).
    if let Some(thresh) = parse_t_of_n(word)? {
        parsed.threshold = Some(thresh);
        return Ok(WordKind::Substantive);
    }

    Err(ThreatParseError::unknown_token(
        word,
        SUGGESTION_VOCAB,
        "token",
    ))
}

fn parse_paren_clause(inner: &str, parsed: &mut ParsedThreat) -> Result<(), ThreatParseError> {
    let trimmed = inner.trim();
    if trimmed.is_empty() {
        return Err(ThreatParseError::new(
            "empty parenthesized clause '()' in threat specification",
        ));
    }

    let parts = split_top_level_commas(trimmed);
    for raw_part in parts {
        let part = raw_part.trim();
        if part.is_empty() {
            return Err(ThreatParseError::new(format!(
                "empty item in parenthesized threat clause '({trimmed})'"
            )));
        }
        parse_paren_item(part, parsed)?;
    }

    Ok(())
}

fn parse_paren_item(item: &str, parsed: &mut ParsedThreat) -> Result<(), ThreatParseError> {
    // 1. Adversary class (`PPT`, `QPT`, `unbounded`).
    if let Some(cls) = parse_adversary_class(item) {
        set_adversary_class(parsed, cls)?;
        return Ok(());
    }

    // 2. `<t>-of-<n>` concrete or symbolic threshold.
    if let Some(thresh) = parse_t_of_n(item)? {
        parsed.threshold = Some(thresh);
        return Ok(());
    }

    // 3. Comparison constraint (`t_corr < threshold`, `depth < delay_T`, `depth < T`, etc.).
    if let Some(ineq) = parse_threshold_inequality(item)? {
        if parsed.threshold.is_none() {
            parsed.threshold = Some(ineq);
        }
        return Ok(());
    }

    // 4. Language / set membership (`x not in L`, `x in L`).
    if is_membership_clause(item) {
        return Ok(());
    }

    // 5. Cloning / piracy / banknote forgery game (`1-to-2 piracy game`, `1-to-2 banknote forgery`).
    if is_cloning_game_clause(item) {
        return Ok(());
    }

    // 6. Mode / security notion / adaptivity keyword inside parens (`CPA`, `CCA`, `malicious`, ...).
    let lower = item.to_ascii_lowercase();
    match lower.as_str() {
        "static" => {
            set_adaptivity(parsed, ThreatAdaptivity::Static)?;
            return Ok(());
        }
        "adaptive" => {
            set_adaptivity(parsed, ThreatAdaptivity::Adaptive)?;
            return Ok(());
        }
        "mobile" => {
            add_mode(parsed, ThreatMode::Mobile);
            set_adaptivity(parsed, ThreatAdaptivity::Mobile)?;
            return Ok(());
        }
        "semi-honest" | "semi_honest" | "semihonest" | "honest-but-curious" | "passive" => {
            add_mode(parsed, ThreatMode::SemiHonest);
            return Ok(());
        }
        "malicious" | "active" | "active_mitm" | "active-mitm" => {
            add_mode(parsed, ThreatMode::Malicious);
            return Ok(());
        }
        "covert" => {
            add_mode(parsed, ThreatMode::Covert);
            return Ok(());
        }
        "byzantine" => {
            add_mode(parsed, ThreatMode::Byzantine);
            return Ok(());
        }
        "concurrent" | "concurrent_ros" | "concurrent-ros" => {
            add_mode(parsed, ThreatMode::Concurrent);
            return Ok(());
        }
        "sequential" | "single_session" | "single-session" => {
            add_mode(parsed, ThreatMode::Sequential);
            return Ok(());
        }
        "cpa" | "ind-cpa" | "ind-eav" | "chosen-plaintext" => {
            add_mode(parsed, ThreatMode::ChosenPlaintext);
            return Ok(());
        }
        "cca" | "cca2" | "ind-cca" | "ind-cca2" | "chosen-ciphertext" => {
            add_mode(parsed, ThreatMode::ChosenCiphertext);
            return Ok(());
        }
        "cma" | "euf-cma" | "chosen-message" => {
            add_mode(parsed, ThreatMode::ChosenMessage);
            return Ok(());
        }
        "quantum" => {
            add_mode(parsed, ThreatMode::Quantum);
            return Ok(());
        }
        "classical" => {
            add_mode(parsed, ThreatMode::Classical);
            return Ok(());
        }
        "algebraic" => {
            add_mode(parsed, ThreatMode::Algebraic);
            return Ok(());
        }
        "soundness" => {
            add_mode(parsed, ThreatMode::Soundness);
            return Ok(());
        }
        _ => {}
    }

    // 7. Query-bound count identifier (`q`, `q_e`, `q_p`, `q_ro`, ...) when `query-bounded` is active.
    if parsed.corruption_modes.contains(&ThreatMode::QueryBounded)
        && is_query_bound_ident(item)
    {
        return Ok(());
    }

    Err(ThreatParseError::unknown_token(
        item,
        PAREN_SUGGESTION_VOCAB,
        "clause inside '(...)'",
    ))
}

fn parse_adversary_class(token: &str) -> Option<AdversaryClass> {
    match token.to_ascii_lowercase().as_str() {
        "ppt" => Some(AdversaryClass::Ppt),
        "qpt" => Some(AdversaryClass::Qpt),
        "unbounded" => Some(AdversaryClass::Unbounded),
        _ => None,
    }
}

fn parse_t_of_n(token: &str) -> Result<Option<ThreatThreshold>, ThreatParseError> {
    let lower = token.to_ascii_lowercase();
    let Some(idx) = lower.find("-of-") else {
        return Ok(None);
    };
    let lhs = &token[..idx];
    let rhs = &token[idx + 4..];
    if lhs.is_empty() || rhs.is_empty() || rhs.contains("-of-") {
        return Err(ThreatParseError {
            message: format!("malformed threshold '{token}'; expected '<t>-of-<n>' (e.g. '1-of-2' or 't-of-n')"),
            bad_token: Some(token.to_string()),
            suggestion: Some("1-of-2".to_string()),
        });
    }
    if let (Some(corrupt), Some(total)) = (parse_nonneg_usize(lhs), parse_nonneg_usize(rhs)) {
        return Ok(Some(ThreatThreshold::Concrete { corrupt, total }));
    }
    if is_valid_ident(lhs) && is_valid_ident(rhs) && lhs.len() <= 16 && rhs.len() <= 16 {
        return Ok(Some(ThreatThreshold::Symbolic {
            corrupt: lhs.to_string(),
            total: rhs.to_string(),
        }));
    }
    Err(ThreatParseError {
        message: format!("malformed threshold '{token}'; expected '<t>-of-<n>' with integer or identifier bounds"),
        bad_token: Some(token.to_string()),
        suggestion: None,
    })
}

fn parse_threshold_inequality(item: &str) -> Result<Option<ThreatThreshold>, ThreatParseError> {
    // Check 2-char operators before 1-char operators so `<=` is not split at `<`.
    let ops = ["<=", ">=", "==", "<", ">"];
    let mut found: Option<(&str, &str, &str)> = None;
    for op in ops {
        if let Some(pos) = item.find(op) {
            let lhs = item[..pos].trim();
            let rhs = item[pos + op.len()..].trim();
            found = Some((lhs, op, rhs));
            break;
        }
    }
    let Some((lhs, op, rhs)) = found else {
        return Ok(None);
    };
    if lhs.is_empty() || rhs.is_empty() {
        return Err(ThreatParseError {
            message: format!("malformed threshold constraint '{item}'"),
            bad_token: Some(item.to_string()),
            suggestion: None,
        });
    }
    let lhs_low = lhs.to_ascii_lowercase();
    let lhs_ok = matches!(
        lhs_low.as_str(),
        "t" | "t_corr" | "corr" | "corrupt" | "depth" | "d" | "q" | "q_e" | "q_p" | "queries"
            | "k" | "threshold" | "rounds" | "size"
    ) || lhs_low.starts_with("t_")
        || lhs_low.starts_with("q_")
        || lhs_low.starts_with("depth_")
        || lhs_low.starts_with("corr_");

    if !lhs_ok || !is_valid_bound_rhs(rhs) {
        return Err(ThreatParseError {
            message: format!(
                "invalid threshold constraint '{item}'; expected e.g. 't_corr < threshold' or 'depth < delay_T'"
            ),
            bad_token: Some(item.to_string()),
            suggestion: None,
        });
    }

    Ok(Some(ThreatThreshold::Inequality {
        lhs: lhs.to_string(),
        op: op.to_string(),
        rhs: rhs.to_string(),
    }))
}

fn is_valid_bound_rhs(rhs: &str) -> bool {
    if parse_nonneg_usize(rhs).is_some() || is_valid_ident(rhs) {
        return true;
    }
    // Allow simple arithmetic like `n / 2`, `n - 1`, `n / 3`.
    for op in ['/', '-', '+', '*'] {
        if let Some(pos) = rhs.find(op) {
            let a = rhs[..pos].trim();
            let b = rhs[pos + 1..].trim();
            let a_ok = parse_nonneg_usize(a).is_some() || is_valid_ident(a);
            let b_ok = parse_nonneg_usize(b).is_some() || is_valid_ident(b);
            if a_ok && b_ok {
                return true;
            }
        }
    }
    false
}

fn is_membership_clause(item: &str) -> bool {
    let words: Vec<&str> = item.split_whitespace().collect();
    match words.as_slice() {
        [lhs, "in", rhs] => is_valid_ident(lhs) && is_valid_ident(rhs),
        [lhs, "not", "in", rhs] => is_valid_ident(lhs) && is_valid_ident(rhs),
        _ => false,
    }
}

fn is_cloning_game_clause(item: &str) -> bool {
    let words: Vec<&str> = item.split_whitespace().collect();
    if words.len() < 2 {
        return false;
    }
    let ratio = words[0];
    let Some(idx) = ratio.to_ascii_lowercase().find("-to-") else {
        return false;
    };
    let lhs = &ratio[..idx];
    let rhs = &ratio[idx + 4..];
    if parse_nonneg_usize(lhs).is_none() || parse_nonneg_usize(rhs).is_none() {
        return false;
    }
    words[1..].iter().all(|w| {
        matches!(
            w.to_ascii_lowercase().as_str(),
            "piracy"
                | "game"
                | "banknote"
                | "forgery"
                | "cloning"
                | "splitting"
                | "counterfeiting"
                | "copy-protection"
        )
    })
}

fn is_query_bound_ident(item: &str) -> bool {
    let bytes = item.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    matches!(bytes[0], b'q' | b'Q')
        && bytes.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn is_valid_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn is_valid_param_scalar(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() {
        return false;
    }
    if parse_nonneg_usize(t).is_some() || is_valid_ident(t) {
        return true;
    }
    // Positive decimal float like `0.5`
    if t.parse::<f64>().is_ok_and(|f| f.is_finite() && f >= 0.0) {
        return true;
    }
    // Simple fraction like `1/2`
    if let Some((a, b)) = t.split_once('/') {
        let a = a.trim();
        let b = b.trim();
        let a_ok = parse_nonneg_usize(a).is_some() || is_valid_ident(a);
        let b_ok = parse_nonneg_usize(b).is_some() || is_valid_ident(b);
        return a_ok && b_ok;
    }
    false
}

fn parse_nonneg_usize(s: &str) -> Option<usize> {
    let t = s.trim();
    if t.is_empty() || t.starts_with('-') || t.starts_with('+') {
        return None;
    }
    let clean: String = t.chars().filter(|c| *c != '_').collect();
    if clean.is_empty() || !clean.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    clean.parse::<usize>().ok()
}

fn split_top_level_commas(input: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut in_quotes = false;
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_quotes = true,
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                parts.push(&input[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(&input[start..]);
    parts
}

fn add_mode(parsed: &mut ParsedThreat, mode: ThreatMode) {
    if !parsed.corruption_modes.contains(&mode) {
        parsed.corruption_modes.push(mode);
    }
}

fn set_adaptivity(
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

fn set_adversary_class(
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

/// Compute case-insensitive Levenshtein edit distance and return the closest
/// valid token when within a tight typo threshold.
pub fn did_you_mean(token: &str, candidates: &[&str]) -> Option<String> {
    let needle = token.trim().to_ascii_lowercase();
    if needle.is_empty() {
        return None;
    }
    let max_dist = match needle.len() {
        1..=3 => 1,
        4..=6 => 2,
        _ => 3,
    };

    let mut best: Option<(usize, &str)> = None;
    for &cand in candidates {
        let clow = cand.to_ascii_lowercase();
        let d = levenshtein(&needle, &clow);
        if d <= max_dist && d < needle.len().max(clow.len()) {
            // Avoid spurious short-token matches when edit distance is half or more of length.
            if needle.len() >= 4 && d * 2 >= needle.len() && d > 1 {
                continue;
            }
            if best.is_none_or(|(bd, _)| d < bd) {
                best = Some((d, cand));
            }
        }
    }

    best.map(|(_, cand)| cand.to_string())
}

fn levenshtein(a: &str, b: &str) -> usize {
    let a_bytes = a.as_bytes();
    let b_bytes = b.as_bytes();
    if a_bytes.is_empty() {
        return b_bytes.len();
    }
    if b_bytes.is_empty() {
        return a_bytes.len();
    }
    let mut prev: Vec<usize> = (0..=b_bytes.len()).collect();
    let mut curr = vec![0usize; b_bytes.len() + 1];
    for (i, &ca) in a_bytes.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &cb) in b_bytes.iter().enumerate() {
            let cost = usize::from(ca != cb);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b_bytes.len()]
}

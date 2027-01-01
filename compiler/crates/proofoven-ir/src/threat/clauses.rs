use super::bounds::{
    is_cloning_game_clause, is_membership_clause, is_query_bound_ident, parse_adversary_class,
    parse_t_of_n, parse_threshold_inequality,
};
use super::lexer::split_top_level_commas;
use super::model::{ParsedThreat, ThreatAdaptivity, ThreatMode, ThreatParseError};
use super::parser::{add_mode, set_adaptivity, set_adversary_class};
use super::suggest::{IDEALIZED_MODEL_NAMES, PAREN_SUGGESTION_VOCAB, SUGGESTION_VOCAB};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WordKind {
    Substantive,
    Phrase,
}

pub(super) fn parse_top_level_word(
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

pub(super) fn parse_paren_clause(
    inner: &str,
    parsed: &mut ParsedThreat,
) -> Result<(), ThreatParseError> {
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
    if parsed.corruption_modes.contains(&ThreatMode::QueryBounded) && is_query_bound_ident(item) {
        return Ok(());
    }

    Err(ThreatParseError::unknown_token(
        item,
        PAREN_SUGGESTION_VOCAB,
        "clause inside '(...)'",
    ))
}

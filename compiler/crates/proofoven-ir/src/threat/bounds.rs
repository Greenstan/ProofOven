use super::model::{AdversaryClass, ThreatParseError, ThreatThreshold};

pub(super) fn parse_adversary_class(token: &str) -> Option<AdversaryClass> {
    match token.to_ascii_lowercase().as_str() {
        "ppt" => Some(AdversaryClass::Ppt),
        "qpt" => Some(AdversaryClass::Qpt),
        "unbounded" => Some(AdversaryClass::Unbounded),
        _ => None,
    }
}

pub(super) fn parse_t_of_n(token: &str) -> Result<Option<ThreatThreshold>, ThreatParseError> {
    let lower = token.to_ascii_lowercase();
    let Some(idx) = lower.find("-of-") else {
        return Ok(None);
    };
    let lhs = &token[..idx];
    let rhs = &token[idx + 4..];
    if lhs.is_empty() || rhs.is_empty() || rhs.contains("-of-") {
        return Err(ThreatParseError {
            message: format!(
                "malformed threshold '{token}'; expected '<t>-of-<n>' (e.g. '1-of-2' or 't-of-n')"
            ),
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
        message: format!(
            "malformed threshold '{token}'; expected '<t>-of-<n>' with integer or identifier bounds"
        ),
        bad_token: Some(token.to_string()),
        suggestion: None,
    })
}

pub(super) fn parse_threshold_inequality(
    item: &str,
) -> Result<Option<ThreatThreshold>, ThreatParseError> {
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
        "t" | "t_corr"
            | "corr"
            | "corrupt"
            | "depth"
            | "d"
            | "q"
            | "q_e"
            | "q_p"
            | "queries"
            | "k"
            | "threshold"
            | "rounds"
            | "size"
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

pub(super) fn is_membership_clause(item: &str) -> bool {
    let words: Vec<&str> = item.split_whitespace().collect();
    match words.as_slice() {
        [lhs, "in", rhs] => is_valid_ident(lhs) && is_valid_ident(rhs),
        [lhs, "not", "in", rhs] => is_valid_ident(lhs) && is_valid_ident(rhs),
        _ => false,
    }
}

pub(super) fn is_cloning_game_clause(item: &str) -> bool {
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

pub(super) fn is_query_bound_ident(item: &str) -> bool {
    let bytes = item.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    matches!(bytes[0], b'q' | b'Q') && bytes.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

pub(super) fn is_valid_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

pub(super) fn is_valid_param_scalar(s: &str) -> bool {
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

pub(super) fn parse_nonneg_usize(s: &str) -> Option<usize> {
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

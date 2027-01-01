use proofoven_syntax::{BinOp, Expr};

use crate::types::CorruptionMode;

/// Parse a protocol/theorem `threat` string into a structured [`CorruptionMode`].
pub fn parse_corruption_mode(threat: &str) -> CorruptionMode {
    let trimmed = threat.trim();
    let lower = trimmed.to_lowercase();

    if let Some(idx) = find_word_ci(&lower, "mobile") {
        let rest = trimmed[idx + "mobile".len()..].trim_start();
        let (threshold, threshold_const) = extract_mobile_threshold(rest);
        return CorruptionMode::Mobile {
            threshold,
            threshold_const,
        };
    }
    if find_word_ci(&lower, "covert").is_some() {
        return CorruptionMode::Covert;
    }
    if lower.contains("semi-honest")
        || lower.contains("semi_honest")
        || lower.contains("semihonest")
        || lower.contains("honest-but-curious")
    {
        return CorruptionMode::SemiHonest;
    }
    if find_word_ci(&lower, "adaptive").is_some() {
        return CorruptionMode::Adaptive;
    }
    if find_word_ci(&lower, "malicious").is_some() {
        return CorruptionMode::Malicious;
    }
    CorruptionMode::Custom(trimmed.to_string())
}

fn find_word_ci(lower: &str, word: &str) -> Option<usize> {
    let bytes = lower.as_bytes();
    let wbytes = word.as_bytes();
    if bytes.len() < wbytes.len() {
        return None;
    }
    for i in 0..=(bytes.len() - wbytes.len()) {
        if &bytes[i..i + wbytes.len()] == wbytes {
            let left_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            let right_ok =
                i + wbytes.len() == bytes.len() || !bytes[i + wbytes.len()].is_ascii_alphanumeric();
            if left_ok && right_ok {
                return Some(i);
            }
        }
    }
    None
}

fn extract_mobile_threshold(rest: &str) -> (Option<String>, Option<u64>) {
    if !rest.starts_with('(') {
        return (None, None);
    }
    // Find matching closing ')'.
    let mut depth = 0usize;
    let mut close_idx = None;
    for (i, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_idx = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let inner = match close_idx {
        Some(end) => rest[1..end].trim(),
        None => rest[1..].trim(),
    };
    if inner.is_empty() {
        return (None, None);
    }

    // Split top-level comma-separated arguments.
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut pdepth = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '{' => pdepth += 1,
            ')' | ']' | '}' => pdepth = pdepth.saturating_sub(1),
            ',' if pdepth == 0 => {
                parts.push(inner[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(inner[start..].trim());

    // Look for explicit `threshold: <expr>` / `threshold = <expr>` / `t: <expr>` first.
    for part in &parts {
        let plower = part.to_lowercase();
        for prefix in ["threshold:", "threshold=", "t:", "t="] {
            if plower.starts_with(prefix) {
                let val = part[prefix.len()..].trim();
                if !val.is_empty() {
                    return (Some(val.to_string()), parse_const_u64_str(val));
                }
            }
        }
        // Also support `threshold : <expr>` with whitespace before `:` or `=`.
        if let Some(sep) = part.find([':', '=']) {
            let key = part[..sep].trim().to_lowercase();
            if key == "threshold" || key == "t" {
                let val = part[sep + 1..].trim();
                if !val.is_empty() {
                    return (Some(val.to_string()), parse_const_u64_str(val));
                }
            }
        }
    }

    // Otherwise treat first positional argument (if not a runtime class like PPT/QPT) as threshold.
    if let Some(first) = parts.first() {
        let fl = first.to_lowercase();
        if !first.is_empty() && !matches!(fl.as_str(), "ppt" | "qpt" | "unbounded") {
            return (Some((*first).to_string()), parse_const_u64_str(first));
        }
    }
    (None, None)
}

fn parse_const_u64_str(s: &str) -> Option<u64> {
    let clean: String = s.trim().chars().filter(|c| *c != '_').collect();
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = clean.strip_prefix("0b").or_else(|| clean.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2).ok()
    } else if let Some(oct) = clean.strip_prefix("0o").or_else(|| clean.strip_prefix("0O")) {
        u64::from_str_radix(oct, 8).ok()
    } else {
        clean.parse::<u64>().ok()
    }
}

/// Evaluate a constant non-negative integer expression if statically known.
pub fn eval_const_u64(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Int(n) if *n >= 0 => u64::try_from(*n).ok(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_u64(&lhs.node)?;
            let r = eval_const_u64(&rhs.node)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div => (r != 0).then(|| l / r),
                BinOp::Mod => (r != 0).then(|| l % r),
                BinOp::Pow => u32::try_from(r).ok().and_then(|e| l.checked_pow(e)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Parse a concrete `<t>-of-<n>` corruption threshold from a `threat` clause
/// (e.g. `"semi-honest (1-of-2, PPT)"` -> `Some((1, 2))`), cleanly ignoring
/// symbolic forms like `"t-of-n"`.
pub fn parse_corruption_threshold(threat: &str) -> Option<(usize, usize)> {
    let bytes = threat.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if bytes[i].is_ascii_digit()
            && (i == 0 || (!bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_'))
        {
            let t_start = i;
            while i < len && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let t_end = i;
            if i + 4 <= len && &threat[i..i + 4].to_ascii_lowercase() == "-of-" {
                let n_start = i + 4;
                let mut j = n_start;
                while j < len && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                let boundary_after =
                    j == len || (!bytes[j].is_ascii_alphanumeric() && bytes[j] != b'_');
                if j > n_start && boundary_after {
                    if let (Ok(t), Ok(n)) = (
                        threat[t_start..t_end].parse::<usize>(),
                        threat[n_start..j].parse::<usize>(),
                    ) {
                        return Some((t, n));
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    None
}

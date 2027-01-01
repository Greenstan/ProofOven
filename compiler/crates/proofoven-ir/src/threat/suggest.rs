pub(super) const IDEALIZED_MODEL_NAMES: &[&str] = &["ROM", "QROM", "AGM", "GGM"];

pub(super) const SUGGESTION_VOCAB: &[&str] = &[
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

pub(super) const PAREN_SUGGESTION_VOCAB: &[&str] = &[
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

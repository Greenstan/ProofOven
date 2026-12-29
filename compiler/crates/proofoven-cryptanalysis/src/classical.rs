use proofoven_ir::{BurnCause, OvenVerdict};
use proofoven_syntax::Span;

use crate::witness::{make_witness_diagnostic, AccessModel, AttackGoal, AttackWitness};

/// Standard English letter frequencies (A..=Z).
const ENGLISH_FREQ: [f64; 26] = [
    0.08167, 0.01492, 0.02782, 0.04253, 0.12702, 0.02228, 0.02015, 0.06094, 0.06966, 0.00153,
    0.00772, 0.04025, 0.02406, 0.06749, 0.07507, 0.01929, 0.00095, 0.05987, 0.06327, 0.09056,
    0.02758, 0.00978, 0.02360, 0.00150, 0.01974, 0.00074,
];

const RANDOM_IOC: f64 = 1.0 / 26.0;

/// Encrypt bytes with a Caesar shift mod 26 (preserving non-alphabetic bytes).
pub fn caesar_encrypt(pt: &[u8], shift: u8) -> Vec<u8> {
    let k = shift % 26;
    pt.iter()
        .map(|&b| {
            if b.is_ascii_uppercase() {
                b'A' + (b - b'A' + k) % 26
            } else if b.is_ascii_lowercase() {
                b'a' + (b - b'a' + k) % 26
            } else {
                b
            }
        })
        .collect()
}

/// Decrypt bytes with a Caesar shift mod 26 (preserving non-alphabetic bytes).
pub fn caesar_decrypt(ct: &[u8], shift: u8) -> Vec<u8> {
    caesar_encrypt(ct, (26 - (shift % 26)) % 26)
}

/// Encrypt bytes with a Vigenere key (ASCII letters or raw shifts 0..26).
pub fn vigenere_encrypt(pt: &[u8], key: &[u8]) -> Vec<u8> {
    if key.is_empty() {
        return pt.to_vec();
    }
    let shifts: Vec<u8> = key.iter().filter_map(|&b| byte_to_shift(b)).collect();
    if shifts.is_empty() {
        return pt.to_vec();
    }
    let mut ki = 0usize;
    pt.iter()
        .map(|&b| {
            if b.is_ascii_uppercase() {
                let s = shifts[ki % shifts.len()];
                ki += 1;
                b'A' + (b - b'A' + s) % 26
            } else if b.is_ascii_lowercase() {
                let s = shifts[ki % shifts.len()];
                ki += 1;
                b'a' + (b - b'a' + s) % 26
            } else {
                b
            }
        })
        .collect()
}

/// Decrypt bytes with a Vigenere key (ASCII letters or raw shifts 0..26).
pub fn vigenere_decrypt(ct: &[u8], key: &[u8]) -> Vec<u8> {
    if key.is_empty() {
        return ct.to_vec();
    }
    let inv_shifts: Vec<u8> = key
        .iter()
        .filter_map(|&b| byte_to_shift(b).map(|s| (26 - s) % 26))
        .collect();
    if inv_shifts.is_empty() {
        return ct.to_vec();
    }
    let mut ki = 0usize;
    ct.iter()
        .map(|&b| {
            if b.is_ascii_uppercase() {
                let s = inv_shifts[ki % inv_shifts.len()];
                ki += 1;
                b'A' + (b - b'A' + s) % 26
            } else if b.is_ascii_lowercase() {
                let s = inv_shifts[ki % inv_shifts.len()];
                ki += 1;
                b'a' + (b - b'a' + s) % 26
            } else {
                b
            }
        })
        .collect()
}

/// Evaluate a standard multi-round Feistel network matching `.oven`'s convention:
/// `(l, r) = (r, l xor F(r, i))` for `i in 0..rounds`.
pub fn eval_feistel(
    mut l: u64,
    mut r: u64,
    rounds: usize,
    round_fn: impl Fn(u64, usize) -> u64,
) -> (u64, u64) {
    for i in 0..rounds {
        let next_l = r;
        let next_r = l ^ round_fn(r, i);
        l = next_l;
        r = next_r;
    }
    (l, r)
}

/// Convert either an ASCII letter or a raw `0..26` alphabet index to `0..26`.
fn byte_to_shift(b: u8) -> Option<u8> {
    if b.is_ascii_uppercase() {
        Some(b - b'A')
    } else if b.is_ascii_lowercase() {
        Some(b - b'a')
    } else if b < 26 {
        Some(b)
    } else {
        None
    }
}

/// Extract alphabetic letters normalized to `0..26` (falls back to raw `0..26` bytes if no ASCII letters exist).
fn extract_alpha_indices(data: &[u8]) -> Vec<u8> {
    let letters: Vec<u8> = data
        .iter()
        .filter_map(|&b| {
            if b.is_ascii_uppercase() {
                Some(b - b'A')
            } else if b.is_ascii_lowercase() {
                Some(b - b'a')
            } else {
                None
            }
        })
        .collect();
    if !letters.is_empty() {
        return letters;
    }
    if data.iter().all(|&b| b < 26) {
        return data.to_vec();
    }
    Vec::new()
}

/// Compute Pearson's chi-squared statistic of `alpha_indices` (each in `0..26`) against English.
pub fn chi_squared_english(alpha_indices: &[u8]) -> f64 {
    if alpha_indices.is_empty() {
        return f64::INFINITY;
    }
    let mut counts = [0usize; 26];
    for &idx in alpha_indices {
        if idx < 26 {
            counts[idx as usize] += 1;
        }
    }
    let n = alpha_indices.len() as f64;
    let mut score = 0.0;
    for i in 0..26 {
        let expected = n * ENGLISH_FREQ[i];
        let diff = counts[i] as f64 - expected;
        score += (diff * diff) / expected;
    }
    score
}

/// Compute the Index of Coincidence (IoC) over `0..26` indices.
pub fn index_of_coincidence(alpha_indices: &[u8]) -> f64 {
    let n = alpha_indices.len();
    if n < 2 {
        return 0.0;
    }
    let mut counts = [0usize; 26];
    for &idx in alpha_indices {
        if idx < 26 {
            counts[idx as usize] += 1;
        }
    }
    let num: usize = counts.iter().map(|&c| c * c.saturating_sub(1)).sum();
    let den = n * (n - 1);
    num as f64 / den as f64
}

fn best_caesar_shift(alpha: &[u8]) -> (u8, f64) {
    let mut best_k = 0u8;
    let mut best_chi = f64::INFINITY;
    for k in 0u8..26 {
        let decrypted: Vec<u8> = alpha.iter().map(|&c| (c + 26 - k) % 26).collect();
        let chi = chi_squared_english(&decrypted);
        if chi < best_chi {
            best_chi = chi;
            best_k = k;
        }
    }
    (best_k, best_chi)
}

/// Break a Caesar encryption oracle (`BRK-19`) by exhaustive shift search over `0..26`
/// and independently verify decryption on two distinct plaintext probes.
pub fn break_caesar_oracle(
    target_name: &str,
    span: Span,
    enc: impl Fn(&[u8]) -> Vec<u8>,
) -> Option<AttackWitness> {
    let probe1 = b"ATTACKATDAWNTHEQUICKBROWNFOXJUMPSOVERTHELAZYDOG";
    let probe2 = b"CRYPTOGRAPHYREQUIRESINDEPENDENTREEXECUTIONVERIFICATION";

    let ct1 = enc(probe1);
    let ct2 = enc(probe2);
    if ct1.len() != probe1.len() || ct2.len() != probe2.len() {
        return None;
    }

    // Try standard ASCII-letter Caesar first, then raw 0..26 index mode.
    let mut recovered = None;
    for k in 0u8..26 {
        let d1 = caesar_decrypt(&ct1, k);
        let d2 = caesar_decrypt(&ct2, k);
        if d1 == probe1 && d2 == probe2 {
            recovered = Some((k, false));
            break;
        }
    }
    if recovered.is_none() {
        let p1_idx = extract_alpha_indices(probe1);
        let p2_idx = extract_alpha_indices(probe2);
        for k in 0u8..26 {
            let d1: Vec<u8> = ct1.iter().map(|&b| (b + 26 - k) % 26).collect();
            let d2: Vec<u8> = ct2.iter().map(|&b| (b + 26 - k) % 26).collect();
            if d1 == p1_idx && d2 == p2_idx {
                recovered = Some((k, true));
                break;
            }
        }
    }

    let (shift, raw_mode) = recovered?;

    // Independent re-execution verification using chi-squared on ct1 and round-trip encryption.
    let ct1_alpha = extract_alpha_indices(&ct1);
    let (chi_k, chi_score) = best_caesar_shift(&ct1_alpha);
    let reexec_ok = if raw_mode {
        let rt1: Vec<u8> = probe1.iter().map(|&b| (b - b'A' + shift) % 26).collect();
        rt1 == ct1
    } else {
        caesar_encrypt(probe1, shift) == ct1 && caesar_decrypt(&ct2, shift) == probe2
    };
    if !reexec_ok {
        return None;
    }

    let summary = format!(
        "Caesar shift cipher `{target_name}` broken by exhaustive key search: recovered key k={shift} (chi2 corroboration k={chi_k}, score={chi_score:.1})."
    );
    let measured_bits = 26f64.log2();
    let repairs = vec![
        "Replace Caesar cipher with an IND-CPA / AEAD scheme (e.g., AES-256-GCM or ChaCha20-Poly1305).".to_string(),
        format!("Measured keyspace size 26 provides only log2(26) = {measured_bits:.4} bits of security."),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-19",
        &repairs,
    );

    Some(AttackWitness {
        attack_id: "BRK-19".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Query oracle on probe1 (len={})", probe1.len()),
            format!("Exhaustively test shifts k in 0..26; match found at k={shift}"),
            format!("Chi-squared frequency check confirms k={chi_k} (chi2={chi_score:.2})"),
            format!("Re-execute dec(enc(probe2), {shift}) == probe2 -> VERIFIED"),
        ],
        recovered_secret: Some(format!("shift={shift}")),
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(2),
        data_bytes: Some((probe1.len() + probe2.len()) as u64),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

/// Recover a monoalphabetic substitution table from the 26-byte encryption of the
/// alphabet `A..=Z` (returns `None` if the output is not a 26-letter permutation).
pub fn recover_substitution_table(ct_alphabet: &[u8]) -> Option<[u8; 26]> {
    let alpha = extract_alpha_indices(ct_alphabet);
    if alpha.len() != 26 {
        return None;
    }
    let mut table = [0u8; 26];
    table.copy_from_slice(&alpha);
    let mut sorted = table;
    sorted.sort_unstable();
    if !(0..26).all(|i| sorted[i] == i as u8) {
        return None;
    }
    Some(table)
}

/// Apply a monoalphabetic substitution table to `0..26` indices.
pub fn substitute_indices(pt: &[u8], table: &[u8; 26]) -> Vec<u8> {
    pt.iter().map(|&c| table[(c % 26) as usize]).collect()
}

/// Break a monoalphabetic substitution encryption oracle (`BRK-24`) via chosen-plaintext
/// table recovery (encrypt the alphabet) and independent fresh-plaintext verification.
///
/// The oracle must be a 26-letter ASCII substitution cipher; returns `None` for identity,
/// affine, or position-dependent (polyalphabetic) ciphers.
pub fn break_substitution_oracle(
    target_name: &str,
    span: Span,
    enc: impl Fn(&[u8]) -> Vec<u8>,
) -> Option<AttackWitness> {
    let alphabet: Vec<u8> = (b'A'..=b'Z').collect();
    let ct_alpha = enc(&alphabet);
    let table = recover_substitution_table(&ct_alpha)?;
    if (0..26).all(|i| table[i] == i as u8) {
        return None;
    }
    // Reject position-dependent / polyalphabetic ciphers with a rotated-alphabet probe.
    let rotated: Vec<u8> = (0..26).map(|i| b'A' + ((i + 7) % 26) as u8).collect();
    let ct_rot = enc(&rotated);
    if ct_rot.len() != 26 {
        return None;
    }
    let rot_idx = extract_alpha_indices(&ct_rot);
    if rot_idx.len() != 26
        || !rotated
            .iter()
            .enumerate()
            .all(|(i, &p)| table[(p - b'A') as usize] == rot_idx[i])
    {
        return None;
    }
    // Reject affine maps (handled by BRK-19/BRK-23).
    for a in 0u8..26 {
        for b in 0u8..26 {
            if (0..26).all(|i| (a * (i as u8) + b) % 26 == table[i]) {
                return None;
            }
        }
    }
    // Fresh verification on a plaintext not used in table recovery.
    let fresh = b"HELLOWORLD";
    let ct_fresh = enc(fresh);
    if ct_fresh.len() != fresh.len() || ct_fresh == fresh {
        return None;
    }
    let fresh_idx = extract_alpha_indices(fresh);
    let ct_idx = extract_alpha_indices(&ct_fresh);
    let predicted = substitute_indices(&fresh_idx, &table);
    if predicted != ct_idx || ct_idx.len() != fresh_idx.len() {
        return None;
    }
    let mut inv = [0u8; 26];
    for (i, &c) in table.iter().enumerate() {
        inv[c as usize] = i as u8;
    }
    if ct_idx.iter().map(|&c| inv[c as usize]).collect::<Vec<_>>() != fresh_idx {
        return None;
    }

    let table_str: String = table.iter().map(|&x| (b'A' + x) as char).collect();
    let keyspace_log2: f64 = (1..=26).map(|i| (i as f64).log2()).sum();
    let summary = format!(
        "Monoalphabetic substitution cipher `{target_name}` broken via chosen-plaintext table recovery: encrypting the alphabet recovered permutation table `{table_str}` (26! ~= 2^{keyspace_log2:.1} keys); verified on fresh plaintext HELLOWORLD."
    );
    let repairs = vec![
        format!(
            "Do not use monoalphabetic substitution ciphers for confidentiality (keyspace 26! ~= 2^{keyspace_log2:.1} is below 128-bit security)."
        ),
        "Use `AES128`/`ChaCha20` (AEAD) with a 128-bit+ key instead.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-24",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-24".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Query oracle on alphabet A..Z -> recovered table `{table_str}`"),
            "Confirm position-independence on rotated alphabet".to_string(),
            "Re-query fresh plaintext HELLOWORLD -> matches table prediction and inverse recovers plaintext -> VERIFIED"
                .to_string(),
        ],
        recovered_secret: Some(format!("substitution_table={table_str}")),
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::ChosenPlaintext),
        queries: Some(3),
        data_bytes: Some((26 + 26 + fresh.len()) as u64),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

/// Break a Caesar ciphertext (`BRK-19`) using English chi-squared frequency analysis
/// and independently verify round-trip encryption `enc(dec(ct, k), k) == ct`.
pub fn break_caesar_ciphertext(
    target_name: &str,
    span: Span,
    ct: &[u8],
) -> Option<AttackWitness> {
    let alpha = extract_alpha_indices(ct);
    if alpha.len() < 4 {
        return None;
    }

    let (shift, best_chi) = best_caesar_shift(&alpha);
    let threshold = 120.0_f64.max(alpha.len() as f64 * 0.8);
    if best_chi >= threshold {
        return None;
    }

    // Re-execute verification: check decrypt followed by re-encrypt restores ciphertext exactly.
    let uses_ascii = ct.iter().any(|b| b.is_ascii_alphabetic());
    let pt = if uses_ascii {
        caesar_decrypt(ct, shift)
    } else {
        ct.iter().map(|&b| (b + 26 - shift) % 26).collect()
    };
    let re_ct = if uses_ascii {
        caesar_encrypt(&pt, shift)
    } else {
        pt.iter().map(|&b| (b + shift) % 26).collect()
    };
    if re_ct != ct {
        return None;
    }

    let preview: String = if uses_ascii {
        pt.iter().take(32).map(|&b| b as char).collect()
    } else {
        pt.iter().take(32).map(|&b| (b'A' + b) as char).collect()
    };

    let summary = format!(
        "Caesar ciphertext on `{target_name}` broken via chi-squared frequency analysis: recovered shift k={shift} (chi2={best_chi:.1})."
    );
    let repairs = vec![
        "Replace Caesar cipher with an IND-CPA / AEAD cipher (e.g., AES-256-GCM or ChaCha20-Poly1305).".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-19",
        &repairs,
    );

    Some(AttackWitness {
        attack_id: "BRK-19".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Extract {} alphabetic symbols from ciphertext", alpha.len()),
            format!("Score all 26 shifts by English chi-squared; best k={shift} (chi2={best_chi:.2})"),
            format!("Recovered plaintext prefix: \"{preview}\""),
            format!("Re-execute enc(dec(ct, {shift}), {shift}) == ct -> VERIFIED"),
        ],
        recovered_secret: Some(format!("shift={shift}")),
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::CiphertextOnly),
        queries: Some(0),
        data_bytes: Some(ct.len() as u64),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

/// Break a repeating-key Vigenere ciphertext (`BRK-20`) using Index of Coincidence (IoC)
/// for key-length recovery and per-column Caesar chi-squared analysis for key recovery.
///
/// Correctly refrains from flagging true one-time Vigenere (`key_len >= msg_len`) where
/// column IoCs remain near random (`1/26 ~= 0.0385`).
pub fn break_vigenere_ciphertext(
    target_name: &str,
    span: Span,
    ct: &[u8],
    max_key_len: usize,
) -> Option<AttackWitness> {
    let alpha = extract_alpha_indices(ct);
    let n = alpha.len();
    // Require enough letters per column so IoC cleanly separates repeating keys from OTP mod 26.
    if n < 24 || max_key_len == 0 {
        return None;
    }

    let limit = max_key_len.min(n / 6).max(1);
    if limit == 1 && n < 24 {
        return None;
    }

    let mut period_iocs: Vec<(usize, f64, f64)> = Vec::new(); // (m, avg_ioc, z_score)
    let mut max_ioc = 0.0_f64;

    for m in 1..=limit {
        let mut sum_ioc = 0.0;
        let mut valid_cols = 0usize;
        for col in 0..m {
            let slice: Vec<u8> = alpha.iter().skip(col).step_by(m).copied().collect();
            if slice.len() >= 4 {
                sum_ioc += index_of_coincidence(&slice);
                valid_cols += 1;
            }
        }
        if valid_cols == 0 {
            continue;
        }
        let avg_ioc = sum_ioc / valid_cols as f64;
        // Standard deviation of mean IoC across m uniform-random columns of avg size c = n / m.
        let c = n as f64 / m as f64;
        let var_per_col = (2.0 / (c * (c - 1.0)).max(1.0)) * (RANDOM_IOC * (1.0 - RANDOM_IOC));
        let std_avg = (var_per_col / valid_cols as f64).sqrt();
        let z = if std_avg > 0.0 {
            (avg_ioc - RANDOM_IOC) / std_avg
        } else {
            0.0
        };
        if avg_ioc > max_ioc {
            max_ioc = avg_ioc;
        }
        period_iocs.push((m, avg_ioc, z));
    }

    // Reject if no period displays statistically significant English-like coincidence.
    let min_ioc_threshold = 0.053;
    if max_ioc < min_ioc_threshold {
        return None;
    }

    // Select the smallest period m whose average IoC reaches at least 88% of the peak
    // and clears both the IoC floor and z-score significance threshold (avoids multiples 2m, 3m).
    let target_floor = (max_ioc * 0.88).max(min_ioc_threshold);
    let (key_len, chosen_ioc, chosen_z) = period_iocs
        .iter()
        .copied()
        .find(|&(_, ioc, z)| ioc >= target_floor && z >= 3.5)?;

    // Recover each key byte by per-column Caesar chi-squared frequency analysis.
    let mut key_shifts = Vec::with_capacity(key_len);
    for col in 0..key_len {
        let slice: Vec<u8> = alpha.iter().skip(col).step_by(key_len).copied().collect();
        let (k, _) = best_caesar_shift(&slice);
        key_shifts.push(k);
    }

    let key_str: String = key_shifts.iter().map(|&k| (b'A' + k) as char).collect();

    // Independent re-execution: decrypt full alpha stream, verify Englishness & round-trip encryption.
    let pt_alpha: Vec<u8> = alpha
        .iter()
        .enumerate()
        .map(|(i, &c)| (c + 26 - key_shifts[i % key_len]) % 26)
        .collect();
    let full_ioc = index_of_coincidence(&pt_alpha);
    let full_chi2 = chi_squared_english(&pt_alpha);
    let chi_limit = 120.0_f64.max(n as f64 * 0.65);
    if full_ioc < 0.052 || full_chi2 >= chi_limit {
        return None;
    }

    let uses_ascii = ct.iter().any(|b| b.is_ascii_alphabetic());
    let reexec_ok = if uses_ascii {
        let pt = vigenere_decrypt(ct, key_str.as_bytes());
        vigenere_encrypt(&pt, key_str.as_bytes()) == ct
    } else {
        let re_ct: Vec<u8> = pt_alpha
            .iter()
            .enumerate()
            .map(|(i, &p)| (p + key_shifts[i % key_len]) % 26)
            .collect();
        re_ct == alpha
    };
    if !reexec_ok {
        return None;
    }

    let pt_preview: String = pt_alpha.iter().take(32).map(|&b| (b'A' + b) as char).collect();
    let summary = format!(
        "Repeating-key Vigenere on `{target_name}` broken via IoC (m={key_len}, IoC={chosen_ioc:.4}, z={chosen_z:.2}) and column chi-squared: recovered key \"{key_str}\"."
    );
    let repairs = vec![
        "Do not reuse Vigenere keys across positions (key_len must be >= msg_len for OTP security).".to_string(),
        "Replace with a modern stream/AEAD cipher (e.g., ChaCha20-Poly1305 or AES-256-GCM) with fresh nonces.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-20",
        &repairs,
    );

    Some(AttackWitness {
        attack_id: "BRK-20".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Analyze {n} alphabetic symbols across candidate key lengths 1..={limit}"),
            format!("IoC peak selects period m={key_len} (avg IoC={chosen_ioc:.4}, z={chosen_z:.2} vs random {RANDOM_IOC:.4})"),
            format!("Per-column Caesar chi-squared recovers key \"{key_str}\""),
            format!("Full plaintext IoC={full_ioc:.4}, chi2={full_chi2:.2}; prefix=\"{pt_preview}\""),
            format!("Re-execute vigenere_encrypt(dec(ct, \"{key_str}\"), \"{key_str}\") == ct -> VERIFIED"),
        ],
        recovered_secret: Some(key_str),
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::CiphertextOnly),
        queries: Some(0),
        data_bytes: Some(ct.len() as u64),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

/// Deterministic SplitMix64 PRNG for reproducible CPA distinguisher probes.
fn next_u64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Run the 1-round and 2-round Feistel chosen-plaintext (CPA) distinguisher (`BRK-21`).
///
/// - **1-round Feistel:** `(L, R) -> (R, L xor F(R))` leaks `L_out == R` (`Adv = 1.0`).
/// - **2-round Feistel:** querying `(L0, R)` and `(L1, R)` with `L0 != L1` proves
///   `L_out0 xor L_out1 == L0 xor L1` (`Adv = 1.0`).
/// - **3-round and 4-round Feistel (Luby-Rackoff):** resists both distinguishers (`Adv ~= 0`).
pub fn distinguish_feistel_cpa(
    target_name: &str,
    span: Span,
    declared_rounds: usize,
    block_enc: impl Fn(u64, u64) -> (u64, u64),
) -> Option<AttackWitness> {
    const TRIALS: usize = 64;
    const VERIFY_TRIALS: usize = 16;

    // Probe 1: 1-round Feistel check (L_out == R, or unswapped R_out == R).
    let test_1r = |seed: u64, count: usize| -> (usize, &'static str) {
        let mut st = seed;
        let mut hits_swap = 0usize;
        let mut hits_noswap = 0usize;
        for _ in 0..count {
            let l = next_u64(&mut st);
            let r = next_u64(&mut st);
            let (l_out, r_out) = block_enc(l, r);
            if l_out == r {
                hits_swap += 1;
            }
            if r_out == r {
                hits_noswap += 1;
            }
        }
        if hits_swap >= hits_noswap {
            (hits_swap, "L_out == R")
        } else {
            (hits_noswap, "R_out == R")
        }
    };

    let (hits1, rel1) = test_1r(0xFE15_7E11_0000_0001, TRIALS);
    if hits1 == TRIALS {
        let (vhits1, vrel1) = test_1r(0xFE15_7E11_C0FF_EE01, VERIFY_TRIALS);
        if vhits1 == VERIFY_TRIALS && vrel1 == rel1 {
            let summary = format!(
                "1-round Feistel `{target_name}` (rounds={declared_rounds}) broken by CPA distinguisher: `{rel1}` holds with advantage 1.0 ({TRIALS}/{TRIALS} probes)."
            );
            let repairs = vec![
                "Increase Feistel round count to >= 3 (Luby-Rackoff minimum for CPA-PRP) or >= 4 for CCA-SPRP.".to_string(),
                "For production symmetric encryption, use AES-256 or ChaCha20 with a full round schedule.".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-21",
                &repairs,
            );
            return Some(AttackWitness {
                attack_id: "BRK-21".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: target_name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Query {TRIALS} random chosen plaintexts (L, R)"),
                    format!("Observe invariant `{rel1}` in {hits1}/{TRIALS} trials (vs 2^-64 for PRP)"),
                    format!("Re-execute independent batch ({VERIFY_TRIALS} fresh trials): {vhits1}/{VERIFY_TRIALS} -> VERIFIED"),
                ],
                recovered_secret: None,
                observed_advantage: Some(1.0),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(1),
                data_bytes: Some(16),
                repair_recipe: repairs,
                diagnostic: diag,
            });
        }
    }

    // Probe 2: 2-round Feistel check ((L0, R), (L1, R) => L_out0 xor L_out1 == L0 xor L1).
    let test_2r = |seed: u64, count: usize| -> (usize, &'static str) {
        let mut st = seed;
        let mut hits_left = 0usize;
        let mut hits_right = 0usize;
        for _ in 0..count {
            let l0 = next_u64(&mut st);
            let mut l1 = next_u64(&mut st);
            if l1 == l0 {
                l1 ^= 1;
            }
            let r = next_u64(&mut st);
            let (lo0, ro0) = block_enc(l0, r);
            let (lo1, ro1) = block_enc(l1, r);
            if (lo0 ^ lo1) == (l0 ^ l1) {
                hits_left += 1;
            }
            if (ro0 ^ ro1) == (l0 ^ l1) {
                hits_right += 1;
            }
        }
        if hits_left >= hits_right {
            (hits_left, "L_out0 xor L_out1 == L0 xor L1")
        } else {
            (hits_right, "R_out0 xor R_out1 == L0 xor L1")
        }
    };

    let (hits2, rel2) = test_2r(0xFE15_7E12_0000_0002, TRIALS);
    if hits2 == TRIALS {
        let (vhits2, vrel2) = test_2r(0xFE15_7E12_C0FF_EE02, VERIFY_TRIALS);
        if vhits2 == VERIFY_TRIALS && vrel2 == rel2 {
            let summary = format!(
                "2-round Feistel `{target_name}` (rounds={declared_rounds}) broken by 2-query CPA distinguisher: `{rel2}` holds with advantage 1.0 ({TRIALS}/{TRIALS} pairs)."
            );
            let repairs = vec![
                "Increase Feistel round count to >= 3 for CPA-PRP (Luby-Rackoff) or >= 4 for CCA-SPRP.".to_string(),
                "In practice, use significantly more rounds (e.g., 16-32+) when using small/simple round functions.".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-21",
                &repairs,
            );
            return Some(AttackWitness {
                attack_id: "BRK-21".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: target_name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Query {TRIALS} chosen-plaintext pairs (L0, R) and (L1, R) with L0 != L1"),
                    format!("Observe invariant `{rel2}` in {hits2}/{TRIALS} pairs (Adv = 1.0)"),
                    format!("Re-execute independent batch ({VERIFY_TRIALS} fresh pairs): {vhits2}/{VERIFY_TRIALS} -> VERIFIED"),
                ],
                recovered_secret: None,
                observed_advantage: Some(1.0),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(2),
                data_bytes: Some(32),
                repair_recipe: repairs,
                diagnostic: diag,
            });
        }
    }

    None
}

/// Run the 3-round Luby-Rackoff Feistel chosen-ciphertext (CCA / SPRP) distinguisher
/// (`BRK-21-CCA`, 3 queries: 2 encryption + 1 decryption).
///
/// For 3-round Feistel without final swap:
/// - Query 1: `(S1, T1) = E(L0, R0)`
/// - Query 2: `(S2, T2) = E(L0 xor delta, R0)` (`delta != 0`)
/// - Query 3: `(L3, R3) = D(S1, T1 xor delta)`
/// - Invariant: `R3 == R0 xor S1 xor S2` (holds with probability 1 for 3-round Feistel,
///   vs `2^-64` for 4-round Feistel / ideal SPRP).
///
/// Also supports 3-round Feistel with a final swap (`D(S1 xor delta, T1)` yields
/// `R3 == R0 xor T1 xor T2`).
pub fn distinguish_feistel_cca(
    target_name: &str,
    span: Span,
    block_enc: impl Fn(u64, u64) -> (u64, u64),
    block_dec: impl Fn(u64, u64) -> (u64, u64),
) -> Option<AttackWitness> {
    const TRIALS: usize = 3;
    const VERIFY_TRIALS: usize = 3;

    // Confirm concrete invertibility on two blocks first.
    let inv_a = (0x1122_3344_5566_7788u64, 0x99AA_BBCC_DDEE_FF01u64);
    let inv_b = (0xCAFE_BABE_1234_5678u64, 0xDEAD_BEEF_8765_4321u64);
    let ct_a = block_enc(inv_a.0, inv_a.1);
    let ct_b = block_enc(inv_b.0, inv_b.1);
    if ct_a == inv_a || block_dec(ct_a.0, ct_a.1) != inv_a || block_dec(ct_b.0, ct_b.1) != inv_b {
        return None;
    }

    let run_batch = |seed: u64, count: usize| -> (usize, usize) {
        let mut st = seed;
        let mut hits_noswap = 0usize;
        let mut hits_swap = 0usize;
        for _ in 0..count {
            let l0 = next_u64(&mut st);
            let r0 = next_u64(&mut st);
            let mut delta = next_u64(&mut st);
            if delta == 0 {
                delta = 1;
            }
            let (s1, t1) = block_enc(l0, r0);
            let (s2, t2) = block_enc(l0 ^ delta, r0);
            let (_, r3_ns) = block_dec(s1, t1 ^ delta);
            if s1 != s2 && r3_ns == (r0 ^ s1 ^ s2) {
                hits_noswap += 1;
            }
            let (_, r3_sw) = block_dec(s1 ^ delta, t1);
            if t1 != t2 && r3_sw == (r0 ^ t1 ^ t2) {
                hits_swap += 1;
            }
        }
        (hits_noswap, hits_swap)
    };

    let (ns, sw) = run_batch(0xFE15_7E13_0000_0003, TRIALS);
    let (vns, vsw) = run_batch(0xFE15_7E13_C0FF_EE03, VERIFY_TRIALS);
    let variant = if ns == TRIALS && vns == VERIFY_TRIALS {
        "D(S1, T1 xor delta).R == R0 xor S1 xor S2"
    } else if sw == TRIALS && vsw == VERIFY_TRIALS {
        "D(S1 xor delta, T1).R == R0 xor T1 xor T2"
    } else {
        return None;
    };

    let summary = format!(
        "3-round Feistel `{target_name}` broken by 3-query Luby-Rackoff CCA (SPRP) distinguisher: `{variant}` holds with advantage 1.0."
    );
    let repairs = vec![
        "Increase Feistel round count to >= 4 for CCA-SPRP security (Luby-Rackoff 1988).".to_string(),
        "Note: 3-round Feistel remains a CPA-PRP; this distinguisher requires chosen-ciphertext (decryption oracle) access.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-21-CCA",
        &repairs,
    );

    Some(AttackWitness {
        attack_id: "BRK-21-CCA".to_string(),
        attack_class: "Distinguisher".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            "Verify concrete invertibility D(E(x)) == x on 2 independent blocks".to_string(),
            format!("Run 3-query CCA distinguisher ({TRIALS} trials): `{variant}` holds in {TRIALS}/{TRIALS} trials (Adv = 1.0 vs 2^-64 for SPRP)"),
            format!("Re-execute independent batch ({VERIFY_TRIALS} fresh trials): {VERIFY_TRIALS}/{VERIFY_TRIALS} -> VERIFIED"),
        ],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::Distinguisher),
        access_model: Some(AccessModel::ChosenCiphertext),
        queries: Some(3),
        data_bytes: Some(48),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

/// Detect ECB mode (`BRK-ECB`) by querying identical blocks `M || M` and verifying `C0 == C1`.
pub fn distinguish_ecb_mode(
    target_name: &str,
    span: Span,
    block_size: usize,
    enc: impl Fn(&[u8]) -> Vec<u8>,
) -> Option<AttackWitness> {
    if block_size == 0 {
        return None;
    }

    let make_pair = |a: u8, b: u8| -> Vec<u8> {
        let mut v = vec![a; block_size];
        v.extend(std::iter::repeat_n(b, block_size));
        v
    };

    let pt_eq = make_pair(0x41, 0x41);
    let pt_ne = make_pair(0x41, 0x42);
    let ct_eq = enc(&pt_eq);
    let ct_ne = enc(&pt_ne);

    if ct_eq.len() < 2 * block_size || ct_ne.len() < 2 * block_size {
        return None;
    }
    let eq_match = ct_eq[..block_size] == ct_eq[block_size..2 * block_size];
    let ne_diff = ct_ne[..block_size] != ct_ne[block_size..2 * block_size];
    if !eq_match || !ne_diff {
        return None;
    }

    // Independent re-execution verification with distinct repeated block 0x5A.
    let pt_eq2 = make_pair(0x5A, 0x5A);
    let ct_eq2 = enc(&pt_eq2);
    if ct_eq2.len() < 2 * block_size
        || ct_eq2[..block_size] != ct_eq2[block_size..2 * block_size]
    {
        return None;
    }

    let summary = format!(
        "ECB mode detected on `{target_name}` (block_size={block_size}): identical blocks M || M produce identical ciphertext blocks C0 == C1 (Adv = 1.0)."
    );
    let repairs = vec![
        "Replace ECB mode with an authenticated randomized/nonce-based mode (AES-256-GCM, AES-GCM-SIV, or ChaCha20-Poly1305).".to_string(),
        "Ensure each message uses a fresh, unique nonce so identical plaintext blocks never map to identical ciphertext blocks.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-ECB",
        &repairs,
    );

    Some(AttackWitness {
        attack_id: "BRK-ECB".to_string(),
        attack_class: "Distinguisher".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Query M || M (0x41*{block_size} || 0x41*{block_size}) -> C0 == C1"),
            format!("Control query M || M' (0x41*{block_size} || 0x42*{block_size}) -> C0 != C1"),
            format!("Re-execute fresh query N || N (0x5A*{block_size} || 0x5A*{block_size}) -> C0 == C1 -> VERIFIED"),
        ],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::Distinguisher),
        access_model: Some(AccessModel::ChosenPlaintext),
        queries: Some(1),
        data_bytes: Some((2 * block_size) as u64),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

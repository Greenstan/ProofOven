use serde::{Deserialize, Serialize};

use super::ascon::splitmix64_next;

// ============================================================================
// 4. ChaCha Reduced-Round ARX Quarter-Round Differential Bias Detector
// ============================================================================

/// Standard RFC 8439 ChaCha quarter-round on indices `(a, b, c, d)`.
#[inline]
pub fn chacha_quarter_round(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    state[a] = state[a].wrapping_add(state[b]);
    state[d] ^= state[a];
    state[d] = state[d].rotate_left(16);

    state[c] = state[c].wrapping_add(state[d]);
    state[b] ^= state[c];
    state[b] = state[b].rotate_left(12);

    state[a] = state[a].wrapping_add(state[b]);
    state[d] ^= state[a];
    state[d] = state[d].rotate_left(8);

    state[c] = state[c].wrapping_add(state[d]);
    state[b] ^= state[c];
    state[b] = state[b].rotate_left(7);
}

/// Apply `rounds` ChaCha rounds (alternating column rounds on odd rounds and diagonal rounds
/// on even rounds, without the final feed-forward addition, matching differential distinguishers).
pub fn chacha_rounds(state: &mut [u32; 16], rounds: usize) {
    for r in 0..rounds {
        if r % 2 == 0 {
            // Column round
            chacha_quarter_round(state, 0, 4, 8, 12);
            chacha_quarter_round(state, 1, 5, 9, 13);
            chacha_quarter_round(state, 2, 6, 10, 14);
            chacha_quarter_round(state, 3, 7, 11, 15);
        } else {
            // Diagonal round
            chacha_quarter_round(state, 0, 5, 10, 15);
            chacha_quarter_round(state, 1, 6, 11, 12);
            chacha_quarter_round(state, 2, 7, 8, 13);
            chacha_quarter_round(state, 3, 4, 9, 14);
        }
    }
}

/// Report of a detected reduced-round ChaCha ARX single-bit differential bias with
/// a concrete verified input/output state pair.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ChaChaDifferentialReport {
    pub cipher: String,
    pub rounds: usize,
    pub input_word: usize,
    pub input_bit: u32,
    pub output_word: usize,
    pub output_bit: u32,
    /// Expected output bit difference (`0` or `1`) of the biased distinguisher.
    pub expected_output_bit_diff: u8,
    /// Empirical probability `Pr[Delta_out_bit == expected_output_bit_diff]` over `samples`.
    pub match_probability: f64,
    /// Distinguishing bias `|2 * Pr[Delta_out_bit == 1] - 1|` in `[0.0, 1.0]`.
    pub bias: f64,
    pub samples: usize,
    pub witness_state1: [u32; 16],
    pub witness_state2: [u32; 16],
    pub witness_out1: [u32; 16],
    pub witness_out2: [u32; 16],
    pub verified: bool,
    pub summary: String,
}

/// Detect the strongest single-bit differential bias on `rounds`-round ChaCha (`rounds` in `1..=3`)
/// by flipping counter/nonce words (`12..16`) across `samples` deterministic random states,
/// and attach a concrete re-executed witness pair.
pub fn detect_chacha_differential_bias(
    rounds: usize,
    samples: usize,
) -> Result<ChaChaDifferentialReport, String> {
    if !(1..=3).contains(&rounds) {
        return Err(format!(
            "ChaCha differential bias detector supports 1..=3 rounds (got {rounds})"
        ));
    }
    let samples = samples.max(64);
    const CONSTANTS: [u32; 4] = [0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574];

    // Candidate single-bit input flips on counter/nonce words (MSB 31 and LSB 0).
    let input_candidates: &[(usize, u32)] = &[
        (12, 31),
        (13, 31),
        (14, 31),
        (15, 31),
        (12, 0),
        (13, 0),
    ];

    let mut best_bias = -1.0_f64;
    let mut best_cfg = (12usize, 31u32, 0usize, 0u32, 1u8, 0.5_f64);

    for &(in_word, in_bit) in input_candidates {
        let mut ones = [[0usize; 32]; 16];
        let mut rng = 0x243F_6A88_85A3_08D3_u64
            ^ ((rounds as u64) << 16)
            ^ ((in_word as u64) << 8)
            ^ (in_bit as u64);

        for _ in 0..samples {
            let mut s1 = [0u32; 16];
            s1[..4].copy_from_slice(&CONSTANTS);
            for slot in &mut s1[4..] {
                rng = splitmix64_next(rng);
                *slot = (rng >> 32) as u32;
            }
            let mut s2 = s1;
            s2[in_word] ^= 1u32 << in_bit;

            chacha_rounds(&mut s1, rounds);
            chacha_rounds(&mut s2, rounds);

            for w in 0..16 {
                let diff = s1[w] ^ s2[w];
                if diff != 0 {
                    for b in 0..32u32 {
                        if ((diff >> b) & 1) != 0 {
                            ones[w][b as usize] += 1;
                        }
                    }
                }
            }
        }

        // Prefer non-trivial output bits that actually flip (prob_one > 0.5) so the witness
        // explicitly demonstrates active differential propagation rather than an untouched bit!
        for w in 0..16 {
            for b in 0..32u32 {
                let p_one = (ones[w][b as usize] as f64) / (samples as f64);
                let bias = (2.0 * p_one - 1.0).abs();
                if p_one > 0.5 && bias > best_bias {
                    best_bias = bias;
                    best_cfg = (in_word, in_bit, w, b, 1u8, p_one);
                }
            }
        }
    }

    let (input_word, input_bit, output_word, output_bit, expected_output_bit_diff, match_probability) =
        best_cfg;

    // Generate a concrete witness pair matching the detected biased output bit.
    let mut rng = 0xCAFE_BABE_1234_5678_u64 ^ (rounds as u64);
    let mut witness = None;
    for _ in 0..1024 {
        let mut s1 = [0u32; 16];
        s1[..4].copy_from_slice(&CONSTANTS);
        for slot in &mut s1[4..] {
            rng = splitmix64_next(rng);
            *slot = (rng >> 32) as u32;
        }
        let mut s2 = s1;
        s2[input_word] ^= 1u32 << input_bit;

        let mut o1 = s1;
        let mut o2 = s2;
        chacha_rounds(&mut o1, rounds);
        chacha_rounds(&mut o2, rounds);

        let bit_diff = (((o1[output_word] ^ o2[output_word]) >> output_bit) & 1) as u8;
        if bit_diff == expected_output_bit_diff {
            witness = Some((s1, s2, o1, o2));
            break;
        }
    }

    let (witness_state1, witness_state2, witness_out1, witness_out2) = witness.ok_or_else(|| {
        format!("failed to find concrete witness pair for ChaCha {rounds}-round bias")
    })?;

    // Independent re-execution verification.
    let mut re1 = witness_state1;
    let mut re2 = witness_state2;
    chacha_rounds(&mut re1, rounds);
    chacha_rounds(&mut re2, rounds);
    let observed_diff = (((re1[output_word] ^ re2[output_word]) >> output_bit) & 1) as u8;
    let verified = (witness_state1[input_word] ^ witness_state2[input_word]) == (1u32 << input_bit)
        && re1 == witness_out1
        && re2 == witness_out2
        && observed_diff == expected_output_bit_diff;

    let summary = format!(
        "ChaCha {rounds}-round ARX differential bias: flip state[{input_word}][bit {input_bit}] -> \
         out[{output_word}][bit {output_bit}]={expected_output_bit_diff} with Pr={match_probability:.4} \
         (bias={best_bias:.4}, samples={samples}, concrete_verified={verified})"
    );

    Ok(ChaChaDifferentialReport {
        cipher: "ChaCha (RFC 8439)".to_string(),
        rounds,
        input_word,
        input_bit,
        output_word,
        output_bit,
        expected_output_bit_diff,
        match_probability,
        bias: best_bias,
        samples,
        witness_state1,
        witness_state2,
        witness_out1,
        witness_out2,
        verified,
        summary,
    })
}


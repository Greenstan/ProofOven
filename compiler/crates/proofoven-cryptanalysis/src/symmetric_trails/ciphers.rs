use super::sbox::{AES_SBOX, PRESENT_SBOX};

// ============================================================================
// 6. Pillar 6.4c — CLAASP-Parity Symmetric Cryptanalysis Engines
//    (a) Impossible-Differential Search (`find_impossible_differential`)
//    (b) Boomerang / BCT MILP Search (`analyze_boomerang_bct`)
//    (c) Rotational-XOR ARX Trail Search (`search_rotational_xor_arx`)
//    (d) Division-Property Integral Search (`search_division_property`)
// ============================================================================

/// Validate that `sbox` is a well-formed bijective permutation of size `2^m` (`4 <= size <= 256`).
/// Returns the bit width `m` on success, or a descriptive error for malformed/non-bijective S-boxes.
pub fn validate_bijective_sbox(sbox: &[u8]) -> Result<usize, String> {
    let n = sbox.len();
    if n < 4 || n > 256 || !n.is_power_of_two() {
        return Err(format!(
            "malformed S-box: length {n} must be a power of 2 in 4..=256"
        ));
    }
    let mut seen = vec![false; n];
    for (idx, &y) in sbox.iter().enumerate() {
        let yi = y as usize;
        if yi >= n {
            return Err(format!(
                "malformed S-box: entry sbox[{idx}] = {y} exceeds range 0..{n}"
            ));
        }
        if seen[yi] {
            return Err(format!(
                "non-bijective S-box: duplicate output value {y} at input {idx}"
            ));
        }
        seen[yi] = true;
    }
    Ok(n.trailing_zeros() as usize)
}

/// Compute the inverse table of a validated bijective S-box.
pub(super) fn invert_sbox(sbox: &[u8]) -> Result<Vec<u8>, String> {
    validate_bijective_sbox(sbox)?;
    let mut inv = vec![0u8; sbox.len()];
    for (x, &y) in sbox.iter().enumerate() {
        inv[y as usize] = x as u8;
    }
    Ok(inv)
}

// --- Real Concrete Reduced-Round AES (for Impossible Differential & Integral Re-Execution) ---

#[inline]
fn gf256_xtime(a: u8) -> u8 {
    let hi = a & 0x80;
    let res = a << 1;
    if hi != 0 { res ^ 0x1b } else { res }
}

/// Standard AES MixColumns on a 16-byte column-major state (`state[c*4 + row]`).
pub(super) fn aes_mix_columns(state: &mut [u8; 16]) {
    for c in 0..4 {
        let i = c * 4;
        let a0 = state[i];
        let a1 = state[i + 1];
        let a2 = state[i + 2];
        let a3 = state[i + 3];
        let t = a0 ^ a1 ^ a2 ^ a3;
        state[i] = a0 ^ t ^ gf256_xtime(a0 ^ a1);
        state[i + 1] = a1 ^ t ^ gf256_xtime(a1 ^ a2);
        state[i + 2] = a2 ^ t ^ gf256_xtime(a2 ^ a3);
        state[i + 3] = a3 ^ t ^ gf256_xtime(a3 ^ a0);
    }
}

/// Standard AES ShiftRows on a 16-byte column-major state (`state[c*4 + row]`).
pub(super) fn aes_shift_rows(state: &mut [u8; 16]) {
    let old = *state;
    for c in 0..4 {
        for row in 0..4 {
            state[c * 4 + row] = old[((c + row) % 4) * 4 + row];
        }
    }
}

/// Execute `rounds` rounds of real AES (SubBytes, ShiftRows, MixColumns on rounds `0..rounds-1`
/// or on all rounds when `final_mix_columns == true`, plus deterministic AddRoundKey).
pub fn aes_encrypt_reduced_rounds(
    mut state: [u8; 16],
    rounds: usize,
    round_keys: &[[u8; 16]],
    final_mix_columns: bool,
) -> [u8; 16] {
    if !round_keys.is_empty() {
        for i in 0..16 {
            state[i] ^= round_keys[0][i];
        }
    }
    for r in 0..rounds {
        for b in &mut state {
            *b = AES_SBOX[*b as usize];
        }
        aes_shift_rows(&mut state);
        if final_mix_columns || r + 1 < rounds {
            aes_mix_columns(&mut state);
        }
        if let Some(rk) = round_keys.get(r + 1) {
            for i in 0..16 {
                state[i] ^= rk[i];
            }
        }
    }
    state
}

/// Standard SPECK-32/64 inverse round (`alpha = 7`, `beta = 2`).
#[inline]
pub fn speck32_inv_round(x1: u16, y1: u16, round_key: u16) -> (u16, u16) {
    let y = (y1 ^ x1).rotate_right(2);
    let x = ((x1 ^ round_key).wrapping_sub(y)).rotate_left(7);
    (x, y)
}

/// Decrypt a 32-bit block `(x, y)` through `round_keys` of SPECK-32/64.
pub fn speck32_64_decrypt(ct: (u16, u16), round_keys: &[u16]) -> (u16, u16) {
    let (mut x, mut y) = ct;
    for &rk in round_keys.iter().rev() {
        (x, y) = speck32_inv_round(x, y, rk);
    }
    (x, y)
}

/// Standard 64-bit PRESENT P-layer bit permutation (`P(i) = (16 * i) mod 63` for `i < 63`, `P(63) = 63`).
#[inline]
pub fn present_p_layer(state: u64) -> u64 {
    let mut out = 0u64;
    for i in 0..64u32 {
        let bit = (state >> i) & 1;
        if bit != 0 {
            let dst = if i == 63 { 63 } else { (16 * i) % 63 };
            out |= 1u64 << dst;
        }
    }
    out
}

/// Execute `rounds` rounds of real 64-bit PRESENT (`PRESENT_SBOX` + `present_p_layer` + round keys).
pub fn present64_encrypt_rounds(mut state: u64, round_keys: &[u64]) -> u64 {
    for &rk in round_keys {
        state ^= rk;
        let mut s_out = 0u64;
        for nib in 0..16u32 {
            let x4 = ((state >> (4 * nib)) & 0xF) as usize;
            s_out |= (PRESENT_SBOX[x4] as u64) << (4 * nib);
        }
        state = present_p_layer(s_out);
    }
    state
}


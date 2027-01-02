use crate::eval::EvalSession;
use crate::stdlib::text_bytes::hex_encode;
use crate::value::Value;
use std::collections::BTreeMap;

// ============================================================================
// FIPS 180-4 SHA-256 Constants & Traced Execution
// ============================================================================

pub const SHA256_H0: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

pub const SHA256_K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4,
    0xab1c_5ed5, 0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe,
    0x9bdc_06a7, 0xc19b_f174, 0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f,
    0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da, 0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
    0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967, 0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc,
    0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85, 0xa2bf_e8a1, 0xa81a_664b,
    0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070, 0x19a4_c116,
    0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7,
    0xc671_78f2,
];

pub struct Sha256TraceData {
    pub digest: [u8; 32],
    pub padded_blocks: Vec<[u8; 64]>,
    pub schedules: Vec<[u32; 64]>,
    pub rounds: Vec<Vec<[u32; 8]>>,
}

pub fn sha256_trace_raw(msg: &[u8]) -> Sha256TraceData {
    let bit_len = (msg.len() as u64).wrapping_mul(8);
    let mut padded = msg.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0x00);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    let mut state = SHA256_H0;
    let mut padded_blocks = Vec::with_capacity(padded.len() / 64);
    let mut schedules = Vec::with_capacity(padded.len() / 64);
    let mut rounds = Vec::with_capacity(padded.len() / 64);

    for chunk in padded.chunks_exact(64) {
        let mut blk = [0u8; 64];
        blk.copy_from_slice(chunk);
        padded_blocks.push(blk);

        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                blk[4 * i],
                blk[4 * i + 1],
                blk[4 * i + 2],
                blk[4 * i + 3],
            ]);
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16]
                .wrapping_add(s0)
                .wrapping_add(w[t - 7])
                .wrapping_add(s1);
        }
        schedules.push(w);

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        let mut block_rounds = Vec::with_capacity(64);
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[t])
                .wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);

            block_rounds.push([a, b, c, d, e, f, g, h]);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
        rounds.push(block_rounds);
    }

    let mut digest = [0u8; 32];
    for i in 0..8 {
        digest[4 * i..4 * i + 4].copy_from_slice(&state[i].to_be_bytes());
    }

    Sha256TraceData {
        digest,
        padded_blocks,
        schedules,
        rounds,
    }
}

pub fn trace_sha256_to_session(data: &[u8], session: &mut EvalSession) -> Vec<u8> {
    let traced = sha256_trace_raw(data);
    for (blk_idx, block_rounds) in traced.rounds.iter().enumerate() {
        for (r, st) in block_rounds.iter().enumerate() {
            session.record_trace(
                "primitive.sha256.round",
                format!(
                    "block={blk_idx} round={r} W={:#010x} state=[{:#010x},{:#010x},{:#010x},{:#010x},{:#010x},{:#010x},{:#010x},{:#010x}]",
                    traced.schedules[blk_idx][r],
                    st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]
                ),
            );
        }
    }
    traced.digest.to_vec()
}

fn sha256_trace_value(msg: &[u8]) -> Value {
    let traced = sha256_trace_raw(msg);
    let mut map = BTreeMap::new();
    map.insert("digest".to_string(), Value::Bytes(traced.digest.to_vec()));
    map.insert(
        "padded_blocks".to_string(),
        Value::List(
            traced
                .padded_blocks
                .into_iter()
                .map(|b| Value::Bytes(b.to_vec()))
                .collect(),
        ),
    );
    map.insert(
        "schedule".to_string(),
        Value::List(
            traced
                .schedules
                .into_iter()
                .map(|w| Value::List(w.into_iter().map(|x| Value::Int(x as i128)).collect()))
                .collect(),
        ),
    );
    map.insert(
        "rounds".to_string(),
        Value::List(
            traced
                .rounds
                .into_iter()
                .map(|blk| {
                    Value::List(
                        blk.into_iter()
                            .map(|st| {
                                Value::List(st.into_iter().map(|x| Value::Int(x as i128)).collect())
                            })
                            .collect(),
                    )
                })
                .collect(),
        ),
    );
    map.insert(
        "initial_h".to_string(),
        Value::List(SHA256_H0.into_iter().map(|x| Value::Int(x as i128)).collect()),
    );
    Value::Map(map)
}

// ============================================================================
// FIPS 197 AES-128 Constants & Traced Execution
// ============================================================================

const AES_SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

const AES_RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

#[inline(always)]
fn xtime(x: u8) -> u8 {
    let hi = x >> 7;
    (x << 1) ^ (0x1b & 0u8.wrapping_sub(hi))
}

fn aes128_expand_key(key: &[u8; 16]) -> [[u8; 16]; 11] {
    let mut rks = [[0u8; 16]; 11];
    rks[0] = *key;
    for r in 1..=10 {
        let prev = rks[r - 1];
        let mut next = [0u8; 16];
        // RotWord + SubWord + Rcon on last 4 bytes of previous round key
        next[0] = prev[0] ^ AES_SBOX[prev[13] as usize] ^ AES_RCON[r - 1];
        next[1] = prev[1] ^ AES_SBOX[prev[14] as usize];
        next[2] = prev[2] ^ AES_SBOX[prev[15] as usize];
        next[3] = prev[3] ^ AES_SBOX[prev[12] as usize];
        for i in 4..16 {
            next[i] = prev[i] ^ next[i - 4];
        }
        rks[r] = next;
    }
    rks
}

fn aes_shift_rows(s: &[u8; 16]) -> [u8; 16] {
    [
        s[0], s[5], s[10], s[15],
        s[4], s[9], s[14], s[3],
        s[8], s[13], s[2], s[7],
        s[12], s[1], s[6], s[11],
    ]
}

fn aes_mix_columns(s: &[u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for c in 0..4 {
        let i = 4 * c;
        let a0 = s[i];
        let a1 = s[i + 1];
        let a2 = s[i + 2];
        let a3 = s[i + 3];
        let t = a0 ^ a1 ^ a2 ^ a3;
        out[i] = a0 ^ t ^ xtime(a0 ^ a1);
        out[i + 1] = a1 ^ t ^ xtime(a1 ^ a2);
        out[i + 2] = a2 ^ t ^ xtime(a2 ^ a3);
        out[i + 3] = a3 ^ t ^ xtime(a3 ^ a0);
    }
    out
}

pub struct Aes128RoundSnapshot {
    pub round: usize,
    pub after_sub_bytes: [u8; 16],
    pub after_shift_rows: [u8; 16],
    pub after_mix_columns: [u8; 16],
    pub after_add_round_key: [u8; 16],
}

pub struct Aes128TraceData {
    pub ciphertext: [u8; 16],
    pub initial_state: [u8; 16],
    pub round_keys: [[u8; 16]; 11],
    pub rounds: Vec<Aes128RoundSnapshot>,
}

pub fn aes128_trace_raw(pt: &[u8; 16], key: &[u8; 16]) -> Aes128TraceData {
    let round_keys = aes128_expand_key(key);
    let mut state = [0u8; 16];
    for i in 0..16 {
        state[i] = pt[i] ^ round_keys[0][i];
    }
    let initial_state = state;

    let mut rounds = Vec::with_capacity(10);
    for r in 1..=10 {
        for b in &mut state {
            *b = AES_SBOX[*b as usize];
        }
        let after_sub_bytes = state;

        state = aes_shift_rows(&state);
        let after_shift_rows = state;

        let after_mix_columns = if r < 10 {
            state = aes_mix_columns(&state);
            state
        } else {
            state
        };

        for i in 0..16 {
            state[i] ^= round_keys[r][i];
        }
        let after_add_round_key = state;

        rounds.push(Aes128RoundSnapshot {
            round: r,
            after_sub_bytes,
            after_shift_rows,
            after_mix_columns,
            after_add_round_key,
        });
    }

    Aes128TraceData {
        ciphertext: state,
        initial_state,
        round_keys,
        rounds,
    }
}

pub fn trace_aes128_to_session(pt: &[u8; 16], key: &[u8; 16], session: &mut EvalSession) -> [u8; 16] {
    let traced = aes128_trace_raw(pt, key);
    session.record_trace(
        "primitive.aes128.round",
        format!("round=0 after_add_round_key={}", hex_encode(&traced.initial_state)),
    );
    for r in &traced.rounds {
        session.record_trace(
            "primitive.aes128.round",
            format!(
                "round={} sub={} shift={} mix={} ark={}",
                r.round,
                hex_encode(&r.after_sub_bytes),
                hex_encode(&r.after_shift_rows),
                hex_encode(&r.after_mix_columns),
                hex_encode(&r.after_add_round_key),
            ),
        );
    }
    traced.ciphertext
}

fn aes128_trace_value(pt: &[u8; 16], key: &[u8; 16]) -> Value {
    let traced = aes128_trace_raw(pt, key);
    let mut map = BTreeMap::new();
    map.insert("ciphertext".to_string(), Value::Bytes(traced.ciphertext.to_vec()));
    map.insert(
        "initial_state".to_string(),
        Value::Bytes(traced.initial_state.to_vec()),
    );
    map.insert(
        "round_keys".to_string(),
        Value::List(
            traced
                .round_keys
                .into_iter()
                .map(|rk| Value::Bytes(rk.to_vec()))
                .collect(),
        ),
    );
    map.insert(
        "rounds".to_string(),
        Value::List(
            traced
                .rounds
                .into_iter()
                .map(|r| {
                    let mut rm = BTreeMap::new();
                    rm.insert("round".to_string(), Value::Int(r.round as i128));
                    rm.insert(
                        "after_sub_bytes".to_string(),
                        Value::Bytes(r.after_sub_bytes.to_vec()),
                    );
                    rm.insert(
                        "after_shift_rows".to_string(),
                        Value::Bytes(r.after_shift_rows.to_vec()),
                    );
                    rm.insert(
                        "after_mix_columns".to_string(),
                        Value::Bytes(r.after_mix_columns.to_vec()),
                    );
                    rm.insert(
                        "after_add_round_key".to_string(),
                        Value::Bytes(r.after_add_round_key.to_vec()),
                    );
                    Value::Map(rm)
                })
                .collect(),
        ),
    );
    Value::Map(map)
}

// ============================================================================
// RFC 8439 ChaCha20 Traced Execution
// ============================================================================

#[inline(always)]
fn chacha_qr(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] ^= s[a];
    s[d] = s[d].rotate_left(16);

    s[c] = s[c].wrapping_add(s[d]);
    s[b] ^= s[c];
    s[b] = s[b].rotate_left(12);

    s[a] = s[a].wrapping_add(s[b]);
    s[d] ^= s[a];
    s[d] = s[d].rotate_left(8);

    s[c] = s[c].wrapping_add(s[d]);
    s[b] ^= s[c];
    s[b] = s[b].rotate_left(7);
}

fn chacha20_trace_value(key: &[u8; 32], nonce: &[u8; 12], counter: u32) -> Value {
    let mut state = [0u32; 16];
    state[0] = 0x6170_7865;
    state[1] = 0x3320_646e;
    state[2] = 0x7962_2d32;
    state[3] = 0x6b20_6574;
    for i in 0..8 {
        state[4 + i] = u32::from_le_bytes([
            key[4 * i],
            key[4 * i + 1],
            key[4 * i + 2],
            key[4 * i + 3],
        ]);
    }
    state[12] = counter;
    for i in 0..3 {
        state[13 + i] = u32::from_le_bytes([
            nonce[4 * i],
            nonce[4 * i + 1],
            nonce[4 * i + 2],
            nonce[4 * i + 3],
        ]);
    }

    let mut working = state;
    let mut double_rounds = Vec::with_capacity(10);
    for _ in 0..10 {
        chacha_qr(&mut working, 0, 4, 8, 12);
        chacha_qr(&mut working, 1, 5, 9, 13);
        chacha_qr(&mut working, 2, 6, 10, 14);
        chacha_qr(&mut working, 3, 7, 11, 15);
        chacha_qr(&mut working, 0, 5, 10, 15);
        chacha_qr(&mut working, 1, 6, 11, 12);
        chacha_qr(&mut working, 2, 7, 8, 13);
        chacha_qr(&mut working, 3, 4, 9, 14);
        double_rounds.push(Value::List(
            working.into_iter().map(|w| Value::Int(w as i128)).collect(),
        ));
    }

    let mut keystream = [0u8; 64];
    for i in 0..16 {
        let word = working[i].wrapping_add(state[i]).to_le_bytes();
        keystream[4 * i..4 * i + 4].copy_from_slice(&word);
    }

    let mut map = BTreeMap::new();
    map.insert("keystream".to_string(), Value::Bytes(keystream.to_vec()));
    map.insert(
        "initial_state".to_string(),
        Value::List(state.into_iter().map(|w| Value::Int(w as i128)).collect()),
    );
    map.insert("double_rounds".to_string(), Value::List(double_rounds));
    Value::Map(map)
}

// ============================================================================
// FIPS 203 Negacyclic NTT (mod 3329) Traced Execution
// ============================================================================

const NTT_Q: i64 = 3329;
const FIPS203_ZETA: i64 = 17;

#[inline]
fn norm_q(x: i64) -> i64 {
    let r = x % NTT_Q;
    if r < 0 { r + NTT_Q } else { r }
}

fn mod_pow_q(base: i64, mut exp: u64) -> i64 {
    let mut b = norm_q(base);
    let mut acc = 1i64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * b) % NTT_Q;
        }
        b = (b * b) % NTT_Q;
        exp >>= 1;
    }
    acc
}

#[inline]
fn bitrev7(x: u8) -> u32 {
    (x.reverse_bits() >> 1) as u32
}

fn ntt_trace_value(coeffs: &[i64]) -> Result<Value, String> {
    let n = coeffs.len();
    if !matches!(n, 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256) {
        return Err(format!(
            "NTT_trace requires power-of-2 length in {{2, 4, 8, 16, 32, 64, 128, 256}}, got {n}"
        ));
    }

    let (result_vec, bit_reversed, stages) = if n == 256 {
        // Exact FIPS 203 Algorithm 9 (7 butterfly layers for len = 128..=2).
        let mut f: Vec<i64> = coeffs.iter().copied().map(norm_q).collect();
        let initial = Value::List(f.iter().map(|&v| Value::Int(v as i128)).collect());
        let mut stages = Vec::with_capacity(7);
        let mut i: u8 = 1;
        let mut len: usize = 128;
        while len >= 2 {
            let mut start = 0usize;
            while start < 256 {
                let z = mod_pow_q(FIPS203_ZETA, bitrev7(i) as u64);
                i = i.wrapping_add(1);
                for j in start..(start + len) {
                    let t = (z * f[j + len]) % NTT_Q;
                    let diff = f[j] - t;
                    f[j + len] = if diff < 0 { diff + NTT_Q } else { diff };
                    let sum = f[j] + t;
                    f[j] = if sum >= NTT_Q { sum - NTT_Q } else { sum };
                }
                start += 2 * len;
            }
            stages.push(Value::List(
                f.iter().map(|&v| Value::Int(v as i128)).collect(),
            ));
            len /= 2;
        }
        (f, initial, stages)
    } else {
        // Exact negacyclic NTT matching stdlib/math/poly.rs::ntt_negacyclic_3329.
        let psi = mod_pow_q(FIPS203_ZETA, (128 / n) as u64);
        let omega = (psi * psi) % NTT_Q;
        let log_n = n.trailing_zeros();

        let mut a = vec![0i64; n];
        let mut psi_pow = 1i64;
        for (i, &val) in coeffs.iter().enumerate() {
            let twisted = (norm_q(val) * psi_pow) % NTT_Q;
            let rev = i.reverse_bits() >> (usize::BITS - log_n);
            a[rev] = twisted;
            psi_pow = (psi_pow * psi) % NTT_Q;
        }
        let bit_reversed = Value::List(a.iter().map(|&v| Value::Int(v as i128)).collect());

        let mut stages = Vec::with_capacity(log_n as usize);
        let mut len = 2usize;
        while len <= n {
            let half = len / 2;
            let wlen = mod_pow_q(omega, (n / len) as u64);
            let mut twiddles = Vec::with_capacity(half);
            let mut w = 1i64;
            for _ in 0..half {
                twiddles.push(w);
                w = (w * wlen) % NTT_Q;
            }
            for chunk in a.chunks_mut(len) {
                for j in 0..half {
                    let u = chunk[j];
                    let v = (chunk[j + half] * twiddles[j]) % NTT_Q;
                    let sum = u + v;
                    chunk[j] = if sum >= NTT_Q { sum - NTT_Q } else { sum };
                    let diff = u - v;
                    chunk[j + half] = if diff < 0 { diff + NTT_Q } else { diff };
                }
            }
            stages.push(Value::List(
                a.iter().map(|&v| Value::Int(v as i128)).collect(),
            ));
            len <<= 1;
        }
        (a, bit_reversed, stages)
    };

    let mut map = BTreeMap::new();
    map.insert(
        "result".to_string(),
        Value::List(result_vec.into_iter().map(|v| Value::Int(v as i128)).collect()),
    );
    map.insert("bit_reversed".to_string(), bit_reversed);
    map.insert("stages".to_string(), Value::List(stages));
    Ok(Value::Map(map))
}

// ============================================================================
// Builtin Dispatch
// ============================================================================

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    _session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "SHA256_trace" => (|| {
            if pos_args.len() != 1 {
                return Err("SHA256_trace(msg) expects 1 argument".to_string());
            }
            let msg = pos_args[0].as_bytes()?;
            Ok(sha256_trace_value(&msg))
        })(),
        "AES128_trace" => (|| {
            if pos_args.len() != 2 {
                return Err("AES128_trace(key, pt) expects 2 arguments".to_string());
            }
            let key_v = pos_args[0].as_bytes()?;
            let pt_v = pos_args[1].as_bytes()?;
            let key: [u8; 16] = key_v
                .try_into()
                .map_err(|_| "AES128_trace requires a 16-byte key".to_string())?;
            let pt: [u8; 16] = pt_v
                .try_into()
                .map_err(|_| "AES128_trace requires a 16-byte plaintext".to_string())?;
            Ok(aes128_trace_value(&pt, &key))
        })(),
        "ChaCha20_trace" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "ChaCha20_trace(key_32, nonce_12, counter_u32) expects 3 arguments".to_string(),
                );
            }
            let key_v = pos_args[0].as_bytes()?;
            let nonce_v = pos_args[1].as_bytes()?;
            let counter_i = pos_args[2].as_i128()?;
            let key: [u8; 32] = key_v
                .try_into()
                .map_err(|_| "ChaCha20_trace requires a 32-byte key".to_string())?;
            let nonce: [u8; 12] = nonce_v
                .try_into()
                .map_err(|_| "ChaCha20_trace requires a 12-byte nonce".to_string())?;
            let counter = u32::try_from(counter_i)
                .map_err(|_| "ChaCha20_trace counter must fit in u32".to_string())?;
            Ok(chacha20_trace_value(&key, &nonce, counter))
        })(),
        "NTT_trace" => (|| {
            if pos_args.len() != 1 {
                return Err("NTT_trace(poly) expects 1 argument".to_string());
            }
            let items = match &pos_args[0] {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "NTT_trace expects a list of integers, got {}",
                        other.type_name()
                    ));
                }
            };
            let mut coeffs = Vec::with_capacity(items.len());
            for item in items {
                let n = item.as_i128()?;
                coeffs.push(norm_q((n % (NTT_Q as i128)) as i64));
            }
            ntt_trace_value(&coeffs)
        })(),
        _ => return None,
    };
    Some(res)
}

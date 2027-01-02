use crate::eval::EvalSession;
use crate::stdlib::text_bytes::hex_encode;
use crate::stdlib::value_to_bytes_compact_tagged;
use crate::value::Value;
use sha2::Digest;
use sha2::Sha256;

// ---------------------------------------------------------------------------
// Stateful deterministic RandomOracle
// ---------------------------------------------------------------------------

pub fn query_random_oracle(oracle_name: &str, input: &[u8], session: &mut EvalSession) -> Vec<u8> {
    let key = hex_encode(input);
    if let Some(existing) = session
        .ro_tables
        .get(oracle_name)
        .and_then(|t| t.get(&key))
        .cloned()
    {
        return existing;
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven::RO::");
    hasher.update(oracle_name.as_bytes());
    hasher.update(b"::");
    hasher.update(input);
    let out = hasher.finalize().as_bytes().to_vec();
    session
        .ro_tables
        .entry(oracle_name.to_string())
        .or_default()
        .insert(key, out.clone());
    out
}

pub(super) fn sha256_bytes(data: &[u8]) -> Vec<u8> {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher.finalize().to_vec()
}

// ---------------------------------------------------------------------------
// Pure-Rust ChaCha20 (RFC 8439 §2.4.2)
// ---------------------------------------------------------------------------

#[inline(always)]
fn chacha_quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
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

pub(super) fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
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
    for _ in 0..10 {
        // Column rounds
        chacha_quarter_round(&mut working, 0, 4, 8, 12);
        chacha_quarter_round(&mut working, 1, 5, 9, 13);
        chacha_quarter_round(&mut working, 2, 6, 10, 14);
        chacha_quarter_round(&mut working, 3, 7, 11, 15);
        // Diagonal rounds
        chacha_quarter_round(&mut working, 0, 5, 10, 15);
        chacha_quarter_round(&mut working, 1, 6, 11, 12);
        chacha_quarter_round(&mut working, 2, 7, 8, 13);
        chacha_quarter_round(&mut working, 3, 4, 9, 14);
    }

    let mut out = [0u8; 64];
    for i in 0..16 {
        let word = working[i].wrapping_add(state[i]).to_le_bytes();
        out[4 * i..4 * i + 4].copy_from_slice(&word);
    }
    out
}

pub fn chacha20_xor(key: &[u8; 32], nonce: &[u8; 12], counter: u32, input: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; input.len()];
    let mut blk_counter = counter;
    for (in_chunk, out_chunk) in input.chunks(64).zip(out.chunks_mut(64)) {
        let ks = chacha20_block(key, blk_counter, nonce);
        for (o, (&b, &k)) in out_chunk.iter_mut().zip(in_chunk.iter().zip(ks.iter())) {
            *o = b ^ k;
        }
        blk_counter = blk_counter.wrapping_add(1);
    }
    out
}

// ---------------------------------------------------------------------------
// Pure-Rust HMAC-SHA256 (RFC 2104 / RFC 4231)
// ---------------------------------------------------------------------------

pub fn hmac_sha256_bytes(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut k_block = [0u8; 64];
    if key.len() > 64 {
        let mut h = Sha256::new();
        h.update(key);
        k_block[..32].copy_from_slice(&h.finalize());
    } else {
        k_block[..key.len()].copy_from_slice(key);
    }

    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= k_block[i];
        opad[i] ^= k_block[i];
    }

    let mut inner = Sha256::new();
    inner.update(ipad);
    inner.update(msg);
    let inner_digest = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(opad);
    outer.update(inner_digest);
    let out_digest = outer.finalize();

    let mut out = [0u8; 32];
    out.copy_from_slice(&out_digest);
    out
}

// ---------------------------------------------------------------------------
// Pure-Rust SHA3-256 (NIST FIPS 202, Keccak-f[1600], rate 136, domain 0x06)
// ---------------------------------------------------------------------------

const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

const KECCAK_RHO: [u32; 25] = [
    0, 1, 62, 28, 27,
    36, 44, 6, 55, 20,
    3, 10, 43, 25, 39,
    41, 45, 15, 21, 8,
    18, 2, 61, 56, 14,
];

fn keccak_f1600(a: &mut [u64; 25]) {
    for &rc in &KECCAK_RC {
        // Theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        let mut d = [0u64; 5];
        for x in 0..5 {
            d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        }
        for y in 0..5 {
            for x in 0..5 {
                a[x + 5 * y] ^= d[x];
            }
        }

        // Rho & Pi
        let mut b = [0u64; 25];
        for y in 0..5 {
            for x in 0..5 {
                let idx = x + 5 * y;
                let dst = y + 5 * ((2 * x + 3 * y) % 5);
                b[dst] = a[idx].rotate_left(KECCAK_RHO[idx]);
            }
        }

        // Chi
        for y in 0..5 {
            for x in 0..5 {
                let row = 5 * y;
                a[x + row] = b[x + row] ^ ((!b[(x + 1) % 5 + row]) & b[(x + 2) % 5 + row]);
            }
        }

        // Iota
        a[0] ^= rc;
    }
}

/// Generic Keccak-f[1600] sponge for NIST FIPS 202 (SHA3-256, SHA3-512, SHAKE128, SHAKE256).
fn keccak_sponge(input: &[u8], rate: usize, domain: u8, out_len: usize) -> Vec<u8> {
    let mut state = [0u64; 25];
    let lanes = rate / 8;

    let mut offset = 0usize;
    while offset + rate <= input.len() {
        let block = &input[offset..offset + rate];
        for i in 0..lanes {
            let lane = u64::from_le_bytes([
                block[8 * i],
                block[8 * i + 1],
                block[8 * i + 2],
                block[8 * i + 3],
                block[8 * i + 4],
                block[8 * i + 5],
                block[8 * i + 6],
                block[8 * i + 7],
            ]);
            state[i] ^= lane;
        }
        keccak_f1600(&mut state);
        offset += rate;
    }

    let mut last = [0u8; 200];
    let rem = input.len() - offset;
    last[..rem].copy_from_slice(&input[offset..]);
    last[rem] ^= domain;
    last[rate - 1] ^= 0x80;
    for i in 0..lanes {
        let lane = u64::from_le_bytes([
            last[8 * i],
            last[8 * i + 1],
            last[8 * i + 2],
            last[8 * i + 3],
            last[8 * i + 4],
            last[8 * i + 5],
            last[8 * i + 6],
            last[8 * i + 7],
        ]);
        state[i] ^= lane;
    }
    keccak_f1600(&mut state);

    let mut out = Vec::with_capacity(out_len);
    let mut block_buf = [0u8; 200];
    while out.len() < out_len {
        for i in 0..lanes {
            block_buf[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
        }
        let take = (out_len - out.len()).min(rate);
        out.extend_from_slice(&block_buf[..take]);
        if out.len() < out_len {
            keccak_f1600(&mut state);
        }
    }
    out
}

pub fn sha3_256_bytes(input: &[u8]) -> [u8; 32] {
    let raw = keccak_sponge(input, 136, 0x06, 32);
    let mut out = [0u8; 32];
    out.copy_from_slice(&raw);
    out
}

pub fn sha3_512_bytes(data: &[u8]) -> [u8; 64] {
    let raw = keccak_sponge(data, 72, 0x06, 64);
    let mut out = [0u8; 64];
    out.copy_from_slice(&raw);
    out
}

pub fn shake128_xof(input: &[u8], out_len: usize) -> Vec<u8> {
    keccak_sponge(input, 168, 0x1F, out_len)
}

pub fn shake256_xof(input: &[u8], out_len: usize) -> Vec<u8> {
    keccak_sponge(input, 136, 0x1F, out_len)
}

/// Incremental SHAKE128 squeeze state for FIPS 203 `SampleNTT` (rate 168 = 56 * 3 bytes).
pub(super) struct Shake128Stream {
    state: [u64; 25],
    buf: [u8; 168],
    pos: usize,
}

impl Shake128Stream {
    pub(super) fn new(input: &[u8]) -> Self {
        const RATE: usize = 168;
        const LANES: usize = RATE / 8;
        let mut state = [0u64; 25];
        let mut offset = 0usize;
        while offset + RATE <= input.len() {
            let block = &input[offset..offset + RATE];
            for i in 0..LANES {
                let lane = u64::from_le_bytes([
                    block[8 * i],
                    block[8 * i + 1],
                    block[8 * i + 2],
                    block[8 * i + 3],
                    block[8 * i + 4],
                    block[8 * i + 5],
                    block[8 * i + 6],
                    block[8 * i + 7],
                ]);
                state[i] ^= lane;
            }
            keccak_f1600(&mut state);
            offset += RATE;
        }
        let mut last = [0u8; RATE];
        let rem = input.len() - offset;
        last[..rem].copy_from_slice(&input[offset..]);
        last[rem] ^= 0x1F;
        last[RATE - 1] ^= 0x80;
        for i in 0..LANES {
            let lane = u64::from_le_bytes([
                last[8 * i],
                last[8 * i + 1],
                last[8 * i + 2],
                last[8 * i + 3],
                last[8 * i + 4],
                last[8 * i + 5],
                last[8 * i + 6],
                last[8 * i + 7],
            ]);
            state[i] ^= lane;
        }
        keccak_f1600(&mut state);

        let mut buf = [0u8; RATE];
        for i in 0..LANES {
            buf[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
        }
        Self { state, buf, pos: 0 }
    }

    #[inline]
    pub(super) fn next_3_bytes(&mut self) -> [u8; 3] {
        if self.pos >= 168 {
            keccak_f1600(&mut self.state);
            for i in 0..21 {
                self.buf[8 * i..8 * i + 8].copy_from_slice(&self.state[i].to_le_bytes());
            }
            self.pos = 0;
        }
        let out = [self.buf[self.pos], self.buf[self.pos + 1], self.buf[self.pos + 2]];
        self.pos += 3;
        out
    }
}


pub(super) fn encode_hash_inputs(args: &[Value]) -> Result<Vec<u8>, String> {
    if args.len() == 1 {
        return match &args[0] {
            Value::Bytes(bs) => Ok(bs.clone()),
            Value::Str(s) => Ok(s.as_bytes().to_vec()),
            other => value_to_bytes_compact_tagged(other),
        };
    }
    let mut buf = Vec::new();
    buf.extend_from_slice(&(args.len() as u64).to_be_bytes());
    for a in args {
        let part = value_to_bytes_compact_tagged(a)?;
        buf.extend_from_slice(&(part.len() as u64).to_be_bytes());
        buf.extend_from_slice(&part);
    }
    Ok(buf)
}

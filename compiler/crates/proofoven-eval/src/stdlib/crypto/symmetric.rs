use aes::Aes128;
use aes::cipher::BlockEncrypt;
use aes::cipher::KeyInit;
use aes::cipher::generic_array::GenericArray;
use super::ct_limbs::ct_eq_bytes;
use super::hashes::{chacha20_block, chacha20_xor};

// ---------------------------------------------------------------------------
// Production Symmetric Primitives: AES-128-GCM, ChaCha20-Poly1305, AES-CMAC,
// AES-CFB / AES-OFB / AES-CTR (NIST SP 800-38A / 38B / 38D, RFC 8439)
// ---------------------------------------------------------------------------

#[inline]
fn aes128_encrypt_block_raw(cipher: &Aes128, block: [u8; 16]) -> [u8; 16] {
    let mut ga = GenericArray::from(block);
    cipher.encrypt_block(&mut ga);
    let mut out = [0u8; 16];
    out.copy_from_slice(&ga);
    out
}

const GHASH_R: u128 = 0xe100_0000_0000_0000_0000_0000_0000_0000u128;

#[inline(always)]
const fn ghash_mul_alpha(v: u128) -> u128 {
    let lsb = v & 1;
    (v >> 1) ^ (GHASH_R & 0u128.wrapping_sub(lsb))
}

const fn build_ghash_reduce4() -> [u128; 16] {
    let mut t = [0u128; 16];
    let mut i = 0usize;
    while i < 16 {
        let mut v = i as u128;
        v = ghash_mul_alpha(v);
        v = ghash_mul_alpha(v);
        v = ghash_mul_alpha(v);
        v = ghash_mul_alpha(v);
        t[i] = v;
        i += 1;
    }
    t
}

/// Compile-time 4-bit reduction table for NIST SP 800-38D bit-reflected GF(2^128).
const GHASH_REDUCE4: [u128; 16] = build_ghash_reduce4();

/// 4-bit Shoup table on the stack for GF(2^128) GHASH multiplication (~6x faster than bit-by-bit).
pub(super) struct GhashTable(pub(super) [u128; 16]);

impl GhashTable {
    #[inline]
    pub(super) fn new(h: u128) -> Self {
        let mut m = [0u128; 16];
        m[8] = h;
        m[4] = ghash_mul_alpha(m[8]);
        m[2] = ghash_mul_alpha(m[4]);
        m[1] = ghash_mul_alpha(m[2]);
        m[3] = m[2] ^ m[1];
        m[5] = m[4] ^ m[1];
        m[6] = m[4] ^ m[2];
        m[7] = m[4] ^ m[3];
        m[9] = m[8] ^ m[1];
        m[10] = m[8] ^ m[2];
        m[11] = m[8] ^ m[3];
        m[12] = m[8] ^ m[4];
        m[13] = m[8] ^ m[5];
        m[14] = m[8] ^ m[6];
        m[15] = m[8] ^ m[7];
        Self(m)
    }

    #[inline]
    pub(super) fn mul(&self, x: u128) -> u128 {
        let mut z = self.0[(x & 0xf) as usize];
        let mut shift = 4u32;
        while shift < 128 {
            z = (z >> 4) ^ GHASH_REDUCE4[(z & 0xf) as usize] ^ self.0[((x >> shift) & 0xf) as usize];
            shift += 4;
        }
        z
    }

    #[inline]
    pub(super) fn update(&self, acc: &mut u128, data: &[u8]) {
        let mut chunks = data.chunks_exact(16);
        for chunk in &mut chunks {
            let mut blk = [0u8; 16];
            blk.copy_from_slice(chunk);
            *acc = self.mul(*acc ^ u128::from_be_bytes(blk));
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut blk = [0u8; 16];
            blk[..rem.len()].copy_from_slice(rem);
            *acc = self.mul(*acc ^ u128::from_be_bytes(blk));
        }
    }
}

fn gcm_inc32(blk: &mut [u8; 16]) {
    let ctr = u32::from_be_bytes([blk[12], blk[13], blk[14], blk[15]]).wrapping_add(1);
    blk[12..16].copy_from_slice(&ctr.to_be_bytes());
}

fn gcm_gctr(cipher: &Aes128, icb: [u8; 16], data: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; data.len()];
    let mut cb = icb;
    for (in_chunk, out_chunk) in data.chunks(16).zip(out.chunks_mut(16)) {
        let ks = aes128_encrypt_block_raw(cipher, cb);
        for (o, (&b, &k)) in out_chunk.iter_mut().zip(in_chunk.iter().zip(ks.iter())) {
            *o = b ^ k;
        }
        gcm_inc32(&mut cb);
    }
    out
}

fn gcm_j0(ghash: &GhashTable, nonce: &[u8]) -> Result<[u8; 16], String> {
    if nonce.is_empty() {
        return Err("AES_GCM requires a non-empty nonce".to_string());
    }
    if nonce.len() == 12 {
        let mut j0 = [0u8; 16];
        j0[..12].copy_from_slice(nonce);
        j0[15] = 1;
        Ok(j0)
    } else {
        let mut acc = 0u128;
        ghash.update(&mut acc, nonce);
        let mut len_blk = [0u8; 16];
        let bit_len = (nonce.len() as u64).wrapping_mul(8);
        len_blk[8..16].copy_from_slice(&bit_len.to_be_bytes());
        acc = ghash.mul(acc ^ u128::from_be_bytes(len_blk));
        Ok(acc.to_be_bytes())
    }
}

fn gcm_compute_tag(
    cipher: &Aes128,
    ghash: &GhashTable,
    j0: [u8; 16],
    aad: &[u8],
    ct: &[u8],
) -> [u8; 16] {
    let mut s = 0u128;
    ghash.update(&mut s, aad);
    ghash.update(&mut s, ct);
    let mut len_blk = [0u8; 16];
    len_blk[0..8].copy_from_slice(&((aad.len() as u64).wrapping_mul(8)).to_be_bytes());
    len_blk[8..16].copy_from_slice(&((ct.len() as u64).wrapping_mul(8)).to_be_bytes());
    s = ghash.mul(s ^ u128::from_be_bytes(len_blk));
    let e_j0 = aes128_encrypt_block_raw(cipher, j0);
    let s_bytes = s.to_be_bytes();
    let mut tag = [0u8; 16];
    for i in 0..16 {
        tag[i] = e_j0[i] ^ s_bytes[i];
    }
    tag
}

pub(super) fn aes128_gcm_encrypt(
    key: &[u8; 16],
    nonce: &[u8],
    aad: &[u8],
    pt: &[u8],
) -> Result<(Vec<u8>, [u8; 16]), String> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let h = u128::from_be_bytes(aes128_encrypt_block_raw(&cipher, [0u8; 16]));
    let ghash = GhashTable::new(h);
    let j0 = gcm_j0(&ghash, nonce)?;
    let mut icb = j0;
    gcm_inc32(&mut icb);
    let ct = gcm_gctr(&cipher, icb, pt);
    let tag = gcm_compute_tag(&cipher, &ghash, j0, aad, &ct);
    Ok((ct, tag))
}

pub(super) fn aes128_gcm_decrypt(
    key: &[u8; 16],
    nonce: &[u8],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
) -> Result<Vec<u8>, String> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let h = u128::from_be_bytes(aes128_encrypt_block_raw(&cipher, [0u8; 16]));
    let ghash = GhashTable::new(h);
    let j0 = gcm_j0(&ghash, nonce)?;
    let expected_tag = gcm_compute_tag(&cipher, &ghash, j0, aad, ct);
    if ct_eq_bytes(&expected_tag, tag) != 0xFF {
        return Err("AES_GCM.decrypt: authentication tag mismatch".to_string());
    }
    let mut icb = j0;
    gcm_inc32(&mut icb);
    Ok(gcm_gctr(&cipher, icb, ct))
}

/// Zero-allocation constant-time Poly1305 (RFC 8439 §2.5) in radix-2^44 (`[u64; 3]` limbs).
struct Poly1305State {
    r0: u64,
    r1: u64,
    r2: u64,
    s1: u64,
    s2: u64,
    h0: u64,
    h1: u64,
    h2: u64,
    pad0: u64,
    pad1: u64,
}

impl Poly1305State {
    #[inline]
    fn new(otk: &[u8; 32]) -> Self {
        let mut b0 = [0u8; 8];
        let mut b1 = [0u8; 8];
        let mut p0 = [0u8; 8];
        let mut p1 = [0u8; 8];
        b0.copy_from_slice(&otk[0..8]);
        b1.copy_from_slice(&otk[8..16]);
        p0.copy_from_slice(&otk[16..24]);
        p1.copy_from_slice(&otk[24..32]);
        let t0 = u64::from_le_bytes(b0) & 0x0fff_fffc_0fff_ffff;
        let t1 = u64::from_le_bytes(b1) & 0x0fff_fffc_0fff_fffc;
        let r0 = t0 & 0x0fff_ffff_ffff;
        let r1 = ((t0 >> 44) | (t1 << 20)) & 0x0fff_ffff_ffff;
        let r2 = (t1 >> 24) & 0x03ff_ffff_ffff;
        Self {
            r0,
            r1,
            r2,
            s1: r1 * 20,
            s2: r2 * 20,
            h0: 0,
            h1: 0,
            h2: 0,
            pad0: u64::from_le_bytes(p0),
            pad1: u64::from_le_bytes(p1),
        }
    }

    #[inline(always)]
    fn block_16(&mut self, blk: &[u8; 16]) {
        let mut b0 = [0u8; 8];
        let mut b1 = [0u8; 8];
        b0.copy_from_slice(&blk[0..8]);
        b1.copy_from_slice(&blk[8..16]);
        let t0 = u64::from_le_bytes(b0);
        let t1 = u64::from_le_bytes(b1);

        let h0 = self.h0 + (t0 & 0x0fff_ffff_ffff);
        let h1 = self.h1 + (((t0 >> 44) | (t1 << 20)) & 0x0fff_ffff_ffff);
        let h2 = self.h2 + ((t1 >> 24) | (1u64 << 40));

        let r0 = self.r0 as u128;
        let r1 = self.r1 as u128;
        let r2 = self.r2 as u128;
        let s1 = self.s1 as u128;
        let s2 = self.s2 as u128;

        let d0 = (h0 as u128) * r0 + (h1 as u128) * s2 + (h2 as u128) * s1;
        let mut d1 = (h0 as u128) * r1 + (h1 as u128) * r0 + (h2 as u128) * s2;
        let mut d2 = (h0 as u128) * r2 + (h1 as u128) * r1 + (h2 as u128) * r0;

        let c = (d0 >> 44) as u64;
        let mut nh0 = (d0 as u64) & 0x0fff_ffff_ffff;
        d1 += c as u128;
        let c = (d1 >> 44) as u64;
        let mut nh1 = (d1 as u64) & 0x0fff_ffff_ffff;
        d2 += c as u128;
        let c = (d2 >> 42) as u64;
        let nh2 = (d2 as u64) & 0x03ff_ffff_ffff;

        nh0 += c * 5;
        let c = nh0 >> 44;
        nh0 &= 0x0fff_ffff_ffff;
        nh1 += c;

        self.h0 = nh0;
        self.h1 = nh1;
        self.h2 = nh2;
    }

    /// Feed `data` zero-padded to a 16-byte multiple (RFC 8439 §2.8 AEAD construction).
    #[inline]
    fn update_padded_16(&mut self, data: &[u8]) {
        let mut chunks = data.chunks_exact(16);
        for chunk in &mut chunks {
            let mut blk = [0u8; 16];
            blk.copy_from_slice(chunk);
            self.block_16(&blk);
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut blk = [0u8; 16];
            blk[..rem.len()].copy_from_slice(rem);
            self.block_16(&blk);
        }
    }

    #[inline]
    fn finalize(self) -> [u8; 16] {
        let mut h0 = self.h0;
        let mut h1 = self.h1;
        let mut h2 = self.h2;

        let c = h1 >> 44;
        h1 &= 0x0fff_ffff_ffff;
        h2 += c;
        let c = h2 >> 42;
        h2 &= 0x03ff_ffff_ffff;
        h0 += c * 5;
        let c = h0 >> 44;
        h0 &= 0x0fff_ffff_ffff;
        h1 += c;
        let c = h1 >> 44;
        h1 &= 0x0fff_ffff_ffff;
        h2 += c;
        let c = h2 >> 42;
        h2 &= 0x03ff_ffff_ffff;
        h0 += c * 5;
        let c = h0 >> 44;
        h0 &= 0x0fff_ffff_ffff;
        h1 += c;

        // Compute g = h + 5 - 2^130; select g iff h >= 2^130 - 5 (branchless).
        let mut g0 = h0 + 5;
        let c = g0 >> 44;
        g0 &= 0x0fff_ffff_ffff;
        let mut g1 = h1 + c;
        let c = g1 >> 44;
        g1 &= 0x0fff_ffff_ffff;
        let g2 = h2.wrapping_add(c).wrapping_sub(1u64 << 42);

        let mask = (g2 >> 63).wrapping_sub(1);
        h0 = (g0 & mask) | (h0 & !mask);
        h1 = (g1 & mask) | (h1 & !mask);
        h2 = (g2 & mask) | (h2 & !mask);

        let f0 = h0 | (h1 << 44);
        let f1 = (h1 >> 20) | (h2 << 24);

        let (o0, carry) = f0.overflowing_add(self.pad0);
        let o1 = f1.wrapping_add(self.pad1).wrapping_add(carry as u64);

        let mut tag = [0u8; 16];
        tag[0..8].copy_from_slice(&o0.to_le_bytes());
        tag[8..16].copy_from_slice(&o1.to_le_bytes());
        tag
    }
}

pub(super) fn chacha20_poly1305_tag(otk: &[u8; 32], aad: &[u8], ct: &[u8]) -> [u8; 16] {
    let mut st = Poly1305State::new(otk);
    st.update_padded_16(aad);
    st.update_padded_16(ct);
    let mut len_blk = [0u8; 16];
    len_blk[0..8].copy_from_slice(&(aad.len() as u64).to_le_bytes());
    len_blk[8..16].copy_from_slice(&(ct.len() as u64).to_le_bytes());
    st.block_16(&len_blk);
    st.finalize()
}

pub(super) fn chacha20_poly1305_encrypt(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    pt: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    let blk0 = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&blk0[..32]);
    let ct = chacha20_xor(key, nonce, 1, pt);
    let tag = chacha20_poly1305_tag(&otk, aad, &ct);
    (ct, tag)
}

pub(super) fn chacha20_poly1305_decrypt(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
) -> Result<Vec<u8>, String> {
    let blk0 = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&blk0[..32]);
    let expected = chacha20_poly1305_tag(&otk, aad, ct);
    if ct_eq_bytes(&expected, tag) != 0xFF {
        return Err("ChaCha20_Poly1305.decrypt: authentication tag mismatch".to_string());
    }
    Ok(chacha20_xor(key, nonce, 1, ct))
}

fn cmac_dbl(b: [u8; 16]) -> [u8; 16] {
    let msb = b[0] >> 7;
    let mut out = [0u8; 16];
    for i in 0..15 {
        out[i] = (b[i] << 1) | (b[i + 1] >> 7);
    }
    out[15] = (b[15] << 1) ^ (0x87 & 0u8.wrapping_sub(msb));
    out
}

pub(super) fn aes128_cmac(key: &[u8; 16], msg: &[u8]) -> [u8; 16] {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let l = aes128_encrypt_block_raw(&cipher, [0u8; 16]);
    let k1 = cmac_dbl(l);
    let k2 = cmac_dbl(k1);

    let (n_blocks, complete) = if msg.is_empty() {
        (1usize, false)
    } else {
        ((msg.len() + 15) / 16, msg.len() % 16 == 0)
    };

    let mut m_last = [0u8; 16];
    let last_off = (n_blocks - 1) * 16;
    if complete {
        for i in 0..16 {
            m_last[i] = msg[last_off + i] ^ k1[i];
        }
    } else {
        let rem = &msg[last_off..];
        m_last[..rem.len()].copy_from_slice(rem);
        m_last[rem.len()] = 0x80;
        for i in 0..16 {
            m_last[i] ^= k2[i];
        }
    }

    let mut x = [0u8; 16];
    for b_idx in 0..(n_blocks - 1) {
        let off = b_idx * 16;
        let mut y = [0u8; 16];
        for i in 0..16 {
            y[i] = x[i] ^ msg[off + i];
        }
        x = aes128_encrypt_block_raw(&cipher, y);
    }
    let mut y = [0u8; 16];
    for i in 0..16 {
        y[i] = x[i] ^ m_last[i];
    }
    aes128_encrypt_block_raw(&cipher, y)
}

pub(super) fn aes128_cfb128(data: &[u8], key: &[u8; 16], iv: &[u8; 16], decrypt: bool) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut feedback = *iv;
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        let ks = aes128_encrypt_block_raw(&cipher, feedback);
        let mut next_fb = [0u8; 16];
        for (i, &b) in chunk.iter().enumerate() {
            let y = b ^ ks[i];
            out.push(y);
            next_fb[i] = if decrypt { b } else { y };
        }
        if chunk.len() == 16 {
            feedback = next_fb;
        }
    }
    out
}

pub(super) fn aes128_ofb128(data: &[u8], key: &[u8; 16], iv: &[u8; 16]) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut state = *iv;
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        state = aes128_encrypt_block_raw(&cipher, state);
        for (i, &b) in chunk.iter().enumerate() {
            out.push(b ^ state[i]);
        }
    }
    out
}

pub(super) fn aes128_ctr128(data: &[u8], key: &[u8; 16], iv: &[u8; 16]) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut counter = u128::from_be_bytes(*iv);
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        let ks = aes128_encrypt_block_raw(&cipher, counter.to_be_bytes());
        for (i, &b) in chunk.iter().enumerate() {
            out.push(b ^ ks[i]);
        }
        counter = counter.wrapping_add(1);
    }
    out
}


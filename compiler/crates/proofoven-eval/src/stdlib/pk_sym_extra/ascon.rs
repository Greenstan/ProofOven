use super::ct_eq_slice;

// ===========================================================================
// 4. Ascon (NIST SP 800-232: Ascon-AEAD128 & Ascon-Hash256)
// ===========================================================================

const ASCON_AEAD128_IV: u64 = 0x0000_1000_808c_0001;
const ASCON_HASH256_IV: u64 = 0x0000_0801_00cc_0002;
const ASCON_RC: [u64; 12] = [
    0xf0, 0xe1, 0xd2, 0xc3, 0xb4, 0xa5, 0x96, 0x87, 0x78, 0x69, 0x5a, 0x4b,
];

#[inline]
fn ascon_permute(s: &mut [u64; 5], rounds: usize) {
    let start = 12 - rounds;
    for &rc in &ASCON_RC[start..12] {
        // 1. Constant addition p_C
        s[2] ^= rc;

        // 2. Substitution layer p_S (5-bit S-box, bit-sliced)
        s[0] ^= s[4];
        s[4] ^= s[3];
        s[2] ^= s[1];
        let t0 = !s[0] & s[1];
        let t1 = !s[1] & s[2];
        let t2 = !s[2] & s[3];
        let t3 = !s[3] & s[4];
        let t4 = !s[4] & s[0];
        s[0] ^= t1;
        s[1] ^= t2;
        s[2] ^= t3;
        s[3] ^= t4;
        s[4] ^= t0;
        s[1] ^= s[0];
        s[0] ^= s[4];
        s[3] ^= s[2];
        s[2] = !s[2];

        // 3. Linear diffusion layer p_L
        s[0] ^= s[0].rotate_right(19) ^ s[0].rotate_right(28);
        s[1] ^= s[1].rotate_right(61) ^ s[1].rotate_right(39);
        s[2] ^= s[2].rotate_right(1) ^ s[2].rotate_right(6);
        s[3] ^= s[3].rotate_right(10) ^ s[3].rotate_right(17);
        s[4] ^= s[4].rotate_right(7) ^ s[4].rotate_right(41);
    }
}

#[inline]
fn load_le_u64(bytes: &[u8]) -> u64 {
    let mut buf = [0u8; 8];
    buf[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(buf)
}

#[inline]
fn low_bytes_mask(n: usize) -> u64 {
    if n >= 8 {
        u64::MAX
    } else if n == 0 {
        0
    } else {
        (1u64 << (8 * n)) - 1
    }
}

fn ascon_aead128_init(key: &[u8; 16], nonce: &[u8; 16], aad: &[u8]) -> ([u64; 5], u64, u64) {
    let mut b = [0u8; 8];
    b.copy_from_slice(&key[0..8]);
    let k0 = u64::from_le_bytes(b);
    b.copy_from_slice(&key[8..16]);
    let k1 = u64::from_le_bytes(b);
    b.copy_from_slice(&nonce[0..8]);
    let n0 = u64::from_le_bytes(b);
    b.copy_from_slice(&nonce[8..16]);
    let n1 = u64::from_le_bytes(b);

    let mut s = [ASCON_AEAD128_IV, k0, k1, n0, n1];
    ascon_permute(&mut s, 12);
    s[3] ^= k0;
    s[4] ^= k1;

    // Associated Data (only if non-empty)
    if !aad.is_empty() {
        let mut chunks = aad.chunks_exact(16);
        for blk in chunks.by_ref() {
            s[0] ^= load_le_u64(&blk[0..8]);
            s[1] ^= load_le_u64(&blk[8..16]);
            ascon_permute(&mut s, 8);
        }
        let rem = chunks.remainder();
        if rem.len() < 8 {
            s[0] ^= load_le_u64(rem) ^ (1u64 << (8 * rem.len()));
        } else {
            s[0] ^= load_le_u64(&rem[0..8]);
            let r2 = &rem[8..];
            s[1] ^= load_le_u64(r2) ^ (1u64 << (8 * r2.len()));
        }
        ascon_permute(&mut s, 8);
    }

    // Domain separation (always executed, SP 800-232 §4.1.2)
    s[4] ^= 1u64 << 63;

    (s, k0, k1)
}

/// NIST SP 800-232 Ascon-AEAD128 authenticated encryption.
pub fn ascon_aead128_encrypt(
    key: &[u8; 16],
    nonce: &[u8; 16],
    aad: &[u8],
    pt: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    let (mut s, k0, k1) = ascon_aead128_init(key, nonce, aad);
    let mut ct = Vec::with_capacity(pt.len());

    let mut chunks = pt.chunks_exact(16);
    for blk in chunks.by_ref() {
        s[0] ^= load_le_u64(&blk[0..8]);
        s[1] ^= load_le_u64(&blk[8..16]);
        ct.extend_from_slice(&s[0].to_le_bytes());
        ct.extend_from_slice(&s[1].to_le_bytes());
        ascon_permute(&mut s, 8);
    }
    let rem = chunks.remainder();
    if rem.len() < 8 {
        s[0] ^= load_le_u64(rem);
        ct.extend_from_slice(&s[0].to_le_bytes()[..rem.len()]);
        s[0] ^= 1u64 << (8 * rem.len());
    } else {
        s[0] ^= load_le_u64(&rem[0..8]);
        ct.extend_from_slice(&s[0].to_le_bytes());
        let r2 = &rem[8..];
        s[1] ^= load_le_u64(r2);
        ct.extend_from_slice(&s[1].to_le_bytes()[..r2.len()]);
        s[1] ^= 1u64 << (8 * r2.len());
    }

    // Finalization
    s[2] ^= k0;
    s[3] ^= k1;
    ascon_permute(&mut s, 12);
    let t0 = s[3] ^ k0;
    let t1 = s[4] ^ k1;

    let mut tag = [0u8; 16];
    tag[0..8].copy_from_slice(&t0.to_le_bytes());
    tag[8..16].copy_from_slice(&t1.to_le_bytes());
    (ct, tag)
}

/// NIST SP 800-232 Ascon-AEAD128 authenticated decryption with constant-time tag verification.
pub fn ascon_aead128_decrypt(
    key: &[u8; 16],
    nonce: &[u8; 16],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
) -> Option<Vec<u8>> {
    let (mut s, k0, k1) = ascon_aead128_init(key, nonce, aad);
    let mut pt = Vec::with_capacity(ct.len());

    let mut chunks = ct.chunks_exact(16);
    for blk in chunks.by_ref() {
        let c0 = load_le_u64(&blk[0..8]);
        let c1 = load_le_u64(&blk[8..16]);
        pt.extend_from_slice(&(s[0] ^ c0).to_le_bytes());
        pt.extend_from_slice(&(s[1] ^ c1).to_le_bytes());
        s[0] = c0;
        s[1] = c1;
        ascon_permute(&mut s, 8);
    }
    let rem = chunks.remainder();
    if rem.len() < 8 {
        let c0 = load_le_u64(rem);
        let p0 = s[0] ^ c0;
        pt.extend_from_slice(&p0.to_le_bytes()[..rem.len()]);
        s[0] = (s[0] & !low_bytes_mask(rem.len())) | c0;
        s[0] ^= 1u64 << (8 * rem.len());
    } else {
        let c0 = load_le_u64(&rem[0..8]);
        pt.extend_from_slice(&(s[0] ^ c0).to_le_bytes());
        s[0] = c0;
        let r2 = &rem[8..];
        let c1 = load_le_u64(r2);
        let p1 = s[1] ^ c1;
        pt.extend_from_slice(&p1.to_le_bytes()[..r2.len()]);
        s[1] = (s[1] & !low_bytes_mask(r2.len())) | c1;
        s[1] ^= 1u64 << (8 * r2.len());
    }

    // Finalization
    s[2] ^= k0;
    s[3] ^= k1;
    ascon_permute(&mut s, 12);
    let t0 = s[3] ^ k0;
    let t1 = s[4] ^ k1;

    let mut expected_tag = [0u8; 16];
    expected_tag[0..8].copy_from_slice(&t0.to_le_bytes());
    expected_tag[8..16].copy_from_slice(&t1.to_le_bytes());

    if ct_eq_slice(&expected_tag, tag) == 1 {
        Some(pt)
    } else {
        None
    }
}

/// NIST SP 800-232 Ascon-Hash256 (32-byte digest).
pub fn ascon_hash256(msg: &[u8]) -> [u8; 32] {
    let mut s = [ASCON_HASH256_IV, 0, 0, 0, 0];
    ascon_permute(&mut s, 12);

    let mut chunks = msg.chunks_exact(8);
    for blk in chunks.by_ref() {
        s[0] ^= load_le_u64(blk);
        ascon_permute(&mut s, 12);
    }
    let rem = chunks.remainder();
    s[0] ^= load_le_u64(rem) ^ (1u64 << (8 * rem.len()));
    ascon_permute(&mut s, 12);

    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&s[0].to_le_bytes());
        if i < 3 {
            ascon_permute(&mut s, 12);
        }
    }
    out
}

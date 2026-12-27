// Rust B3: Modern AEAD + Hash Batch (AES-128-GCM + RFC 8439 ChaCha20-Poly1305 + SHA-256)
use aes::cipher::{generic_array::GenericArray, BlockEncrypt, KeyInit};
use aes::Aes128;
use sha2::{Digest, Sha256};
use std::env;

#[inline]
fn aes_block(cipher: &Aes128, mut blk: [u8; 16]) -> [u8; 16] {
    cipher.encrypt_block(GenericArray::from_mut_slice(&mut blk));
    blk
}

fn ghash_mul(x: u128, y: u128) -> u128 {
    let mut z = 0u128;
    let mut v = y;
    for i in 0..128 {
        if ((x >> (127 - i)) & 1) != 0 {
            z ^= v;
        }
        let lsb = v & 1;
        v >>= 1;
        if lsb != 0 {
            v ^= 0xE100_0000_0000_0000_0000_0000_0000_0000u128;
        }
    }
    z
}

fn ghash_update(h: u128, acc: &mut u128, data: &[u8]) {
    for chunk in data.chunks(16) {
        let mut blk = [0u8; 16];
        blk[..chunk.len()].copy_from_slice(chunk);
        *acc = ghash_mul(*acc ^ u128::from_be_bytes(blk), h);
    }
}

fn gcm_inc32(cb: &mut [u8; 16]) {
    let c = u32::from_be_bytes([cb[12], cb[13], cb[14], cb[15]]).wrapping_add(1);
    cb[12..16].copy_from_slice(&c.to_be_bytes());
}

fn gcm_gctr(cipher: &Aes128, mut cb: [u8; 16], data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        let ks = aes_block(cipher, cb);
        for (&b, &k) in chunk.iter().zip(ks.iter()) {
            out.push(b ^ k);
        }
        gcm_inc32(&mut cb);
    }
    out
}

fn gcm_tag(cipher: &Aes128, h: u128, j0: [u8; 16], aad: &[u8], ct: &[u8]) -> [u8; 16] {
    let mut s = 0u128;
    ghash_update(h, &mut s, aad);
    ghash_update(h, &mut s, ct);
    let mut len_blk = [0u8; 16];
    len_blk[0..8].copy_from_slice(&((aad.len() as u64) * 8).to_be_bytes());
    len_blk[8..16].copy_from_slice(&((ct.len() as u64) * 8).to_be_bytes());
    s = ghash_mul(s ^ u128::from_be_bytes(len_blk), h);
    let e_j0 = aes_block(cipher, j0);
    let sb = s.to_be_bytes();
    let mut tag = [0u8; 16];
    for i in 0..16 {
        tag[i] = e_j0[i] ^ sb[i];
    }
    tag
}

fn aes128_gcm_encrypt(cipher: &Aes128, h: u128, nonce: &[u8; 12], aad: &[u8], pt: &[u8]) -> (Vec<u8>, [u8; 16]) {
    let mut j0 = [0u8; 16];
    j0[..12].copy_from_slice(nonce);
    j0[15] = 1;
    let mut icb = j0;
    gcm_inc32(&mut icb);
    let ct = gcm_gctr(cipher, icb, pt);
    let tag = gcm_tag(cipher, h, j0, aad, &ct);
    (ct, tag)
}

fn aes128_gcm_decrypt(cipher: &Aes128, h: u128, nonce: &[u8; 12], aad: &[u8], ct: &[u8], tag: &[u8; 16]) -> Vec<u8> {
    let mut j0 = [0u8; 16];
    j0[..12].copy_from_slice(nonce);
    j0[15] = 1;
    let expected = gcm_tag(cipher, h, j0, aad, ct);
    assert_eq!(&expected, tag, "AES-GCM tag mismatch");
    let mut icb = j0;
    gcm_inc32(&mut icb);
    gcm_gctr(cipher, icb, ct)
}

#[inline]
fn qr(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]); s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]); s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]); s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]); s[b] = (s[b] ^ s[c]).rotate_left(7);
}

fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut init = [0u32; 16];
    init[0] = 0x61707865; init[1] = 0x3320646e; init[2] = 0x79622d32; init[3] = 0x6b206574;
    for i in 0..8 {
        init[4 + i] = u32::from_le_bytes(key[4 * i..4 * i + 4].try_into().unwrap());
    }
    init[12] = counter;
    init[13] = u32::from_le_bytes(nonce[0..4].try_into().unwrap());
    init[14] = u32::from_le_bytes(nonce[4..8].try_into().unwrap());
    init[15] = u32::from_le_bytes(nonce[8..12].try_into().unwrap());

    let mut st = init;
    for _ in 0..10 {
        qr(&mut st, 0, 4, 8, 12);  qr(&mut st, 1, 5, 9, 13);
        qr(&mut st, 2, 6, 10, 14); qr(&mut st, 3, 7, 11, 15);
        qr(&mut st, 0, 5, 10, 15); qr(&mut st, 1, 6, 11, 12);
        qr(&mut st, 2, 7, 8, 13);  qr(&mut st, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[4 * i..4 * i + 4].copy_from_slice(&st[i].wrapping_add(init[i]).to_le_bytes());
    }
    out
}

fn chacha20_xor(key: &[u8; 32], nonce: &[u8; 12], counter: u32, data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    for (idx, chunk) in data.chunks(64).enumerate() {
        let ks = chacha20_block(key, counter + idx as u32, nonce);
        for (&b, &k) in chunk.iter().zip(ks.iter()) {
            out.push(b ^ k);
        }
    }
    out
}

// Fast RFC 8439 Poly1305 (5x26-bit Donna limbs)
fn poly1305_mac(otk: &[u8; 32], msg: &[u8]) -> [u8; 16] {
    let t0 = u32::from_le_bytes(otk[0..4].try_into().unwrap());
    let t1 = u32::from_le_bytes(otk[4..8].try_into().unwrap());
    let t2 = u32::from_le_bytes(otk[8..12].try_into().unwrap());
    let t3 = u32::from_le_bytes(otk[12..16].try_into().unwrap());

    let r0 = (t0 & 0x03ff_ffff) as u64;
    let r1 = (((t0 >> 26) | (t1 << 6)) & 0x03ff_ff03) as u64;
    let r2 = (((t1 >> 20) | (t2 << 12)) & 0x03ff_c0ff) as u64;
    let r3 = (((t2 >> 14) | (t3 << 18)) & 0x03f0_3fff) as u64;
    let r4 = ((t3 >> 8) & 0x000f_ffff) as u64;

    let s1 = r1 * 5;
    let s2 = r2 * 5;
    let s3 = r3 * 5;
    let s4 = r4 * 5;

    let (mut h0, mut h1, mut h2, mut h3, mut h4) = (0u64, 0u64, 0u64, 0u64, 0u64);
    for chunk in msg.chunks(16) {
        let mut buf = [0u8; 17];
        buf[..chunk.len()].copy_from_slice(chunk);
        buf[chunk.len()] = 1;
        let b0 = u32::from_le_bytes(buf[0..4].try_into().unwrap()) as u64;
        let b1 = u32::from_le_bytes(buf[4..8].try_into().unwrap()) as u64;
        let b2 = u32::from_le_bytes(buf[8..12].try_into().unwrap()) as u64;
        let b3 = u32::from_le_bytes(buf[12..16].try_into().unwrap()) as u64;
        let hibit = (buf[16] as u64) << 24;

        h0 += b0 & 0x03ff_ffff;
        h1 += ((b0 >> 26) | (b1 << 6)) & 0x03ff_ffff;
        h2 += ((b1 >> 20) | (b2 << 12)) & 0x03ff_ffff;
        h3 += ((b2 >> 14) | (b3 << 18)) & 0x03ff_ffff;
        h4 += (b3 >> 8) | hibit;

        let d0 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
        let mut d1 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2;
        let mut d2 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3;
        let mut d3 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4;
        let mut d4 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0;

        let mut c = d0 >> 26; h0 = d0 & 0x03ff_ffff;
        d1 += c; c = d1 >> 26; h1 = d1 & 0x03ff_ffff;
        d2 += c; c = d2 >> 26; h2 = d2 & 0x03ff_ffff;
        d3 += c; c = d3 >> 26; h3 = d3 & 0x03ff_ffff;
        d4 += c; c = d4 >> 26; h4 = d4 & 0x03ff_ffff;
        h0 += c * 5; c = h0 >> 26; h0 &= 0x03ff_ffff;
        h1 += c;
    }

    let mut c = h1 >> 26; h1 &= 0x03ff_ffff;
    h2 += c; c = h2 >> 26; h2 &= 0x03ff_ffff;
    h3 += c; c = h3 >> 26; h3 &= 0x03ff_ffff;
    h4 += c; c = h4 >> 26; h4 &= 0x03ff_ffff;
    h0 += c * 5; c = h0 >> 26; h0 &= 0x03ff_ffff;
    h1 += c;

    let mut g0 = h0.wrapping_add(5); c = g0 >> 26; g0 &= 0x03ff_ffff;
    let mut g1 = h1.wrapping_add(c); c = g1 >> 26; g1 &= 0x03ff_ffff;
    let mut g2 = h2.wrapping_add(c); c = g2 >> 26; g2 &= 0x03ff_ffff;
    let mut g3 = h3.wrapping_add(c); c = g3 >> 26; g3 &= 0x03ff_ffff;
    let g4 = h4.wrapping_add(c).wrapping_sub(1 << 26);

    let mask = (g4 >> 63).wrapping_sub(1);
    let nmask = !mask;
    h0 = (h0 & nmask) | (g0 & mask);
    h1 = (h1 & nmask) | (g1 & mask);
    h2 = (h2 & nmask) | (g2 & mask);
    h3 = (h3 & nmask) | (g3 & mask);
    h4 = (h4 & nmask) | (g4 & mask);

    let mut f0 = ((h0) | (h1 << 26)) & 0xffff_ffff;
    let mut f1 = ((h1 >> 6) | (h2 << 20)) & 0xffff_ffff;
    let mut f2 = ((h2 >> 12) | (h3 << 14)) & 0xffff_ffff;
    let mut f3 = ((h3 >> 18) | (h4 << 8)) & 0xffff_ffff;

    f0 += u32::from_le_bytes(otk[16..20].try_into().unwrap()) as u64;
    f1 += (f0 >> 32) + u32::from_le_bytes(otk[20..24].try_into().unwrap()) as u64;
    f2 += (f1 >> 32) + u32::from_le_bytes(otk[24..28].try_into().unwrap()) as u64;
    f3 += (f2 >> 32) + u32::from_le_bytes(otk[28..32].try_into().unwrap()) as u64;

    let mut tag = [0u8; 16];
    tag[0..4].copy_from_slice(&(f0 as u32).to_le_bytes());
    tag[4..8].copy_from_slice(&(f1 as u32).to_le_bytes());
    tag[8..12].copy_from_slice(&(f2 as u32).to_le_bytes());
    tag[12..16].copy_from_slice(&(f3 as u32).to_le_bytes());
    tag
}

fn chacha20_poly1305_tag(otk: &[u8; 32], aad: &[u8], ct: &[u8]) -> [u8; 16] {
    let aad_pad = (16 - (aad.len() % 16)) % 16;
    let ct_pad = (16 - (ct.len() % 16)) % 16;
    let mut buf = Vec::with_capacity(aad.len() + aad_pad + ct.len() + ct_pad + 16);
    buf.extend_from_slice(aad);
    buf.resize(buf.len() + aad_pad, 0);
    buf.extend_from_slice(ct);
    buf.resize(buf.len() + ct_pad, 0);
    buf.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    buf.extend_from_slice(&(ct.len() as u64).to_le_bytes());
    poly1305_mac(otk, &buf)
}

fn chacha20_poly1305_encrypt(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], pt: &[u8]) -> (Vec<u8>, [u8; 16]) {
    let blk0 = chacha20_block(key, 0, nonce);
    let otk: [u8; 32] = blk0[..32].try_into().unwrap();
    let ct = chacha20_xor(key, nonce, 1, pt);
    let tag = chacha20_poly1305_tag(&otk, aad, &ct);
    (ct, tag)
}

fn chacha20_poly1305_decrypt(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], ct: &[u8], tag: &[u8; 16]) -> Vec<u8> {
    let blk0 = chacha20_block(key, 0, nonce);
    let otk: [u8; 32] = blk0[..32].try_into().unwrap();
    let expected = chacha20_poly1305_tag(&otk, aad, ct);
    assert_eq!(&expected, tag, "ChaCha20-Poly1305 tag mismatch");
    chacha20_xor(key, nonce, 1, ct)
}

fn main() {
    let n: usize = env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(100);
    let k16: [u8; 16] = [
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
        0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
    ];
    let k32: [u8; 32] = [
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
        0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
        0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
        0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f,
    ];
    let aad: [u8; 16] = [
        0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef,
        0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef,
    ];
    let mut pt = [0u8; 64];
    let blk: [u8; 16] = [
        0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
        0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
    ];
    for c in 0..4 {
        pt[16 * c..16 * (c + 1)].copy_from_slice(&blk);
    }

    let kat_tag1: [u8; 16] = [
        0x07, 0xb9, 0x02, 0xda, 0x20, 0x90, 0x65, 0x7e,
        0x7a, 0xef, 0x6e, 0x12, 0x4d, 0xe6, 0xce, 0xa0,
    ];
    let kat_tag2: [u8; 16] = [
        0x41, 0xf6, 0xc9, 0xc5, 0x12, 0x2a, 0xae, 0xe8,
        0x72, 0x50, 0x27, 0xd4, 0x1c, 0x95, 0x95, 0xfc,
    ];
    let kat_hash: [u8; 32] = [
        0x7e, 0x11, 0x98, 0xbd, 0x8c, 0x12, 0x56, 0xa9,
        0xda, 0xb5, 0x4a, 0x12, 0x8d, 0x38, 0x09, 0x22,
        0x4a, 0x23, 0x4e, 0x9a, 0x1c, 0x8b, 0x70, 0xc6,
        0x1c, 0x94, 0x18, 0xe7, 0x66, 0xa9, 0x92, 0xad,
    ];

    let cipher = Aes128::new(GenericArray::from_slice(&k16));
    let gcm_h = u128::from_be_bytes(aes_block(&cipher, [0u8; 16]));
    let mut nonce = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x00, 0x00, 0x00, 0x00];

    for i in 0..n {
        nonce[10] = ((i >> 8) & 0xff) as u8;
        nonce[11] = (i & 0xff) as u8;

        let (ct1, tag1) = aes128_gcm_encrypt(&cipher, gcm_h, &nonce, &aad, &pt);
        assert_eq!(aes128_gcm_decrypt(&cipher, gcm_h, &nonce, &aad, &ct1, &tag1).as_slice(), &pt);

        let (ct2, tag2) = chacha20_poly1305_encrypt(&k32, &nonce, &aad, &pt);
        assert_eq!(chacha20_poly1305_decrypt(&k32, &nonce, &aad, &ct2, &tag2).as_slice(), &pt);

        let mut h = Sha256::new();
        h.update(&ct1);
        h.update(&tag1);
        h.update(&ct2);
        h.update(&tag2);
        let digest = h.finalize();
        assert_eq!(digest.len(), 32);
        if i == 0 {
            assert_eq!(tag1, kat_tag1);
            assert_eq!(tag2, kat_tag2);
            assert_eq!(digest.as_slice(), &kat_hash);
        }
    }
}

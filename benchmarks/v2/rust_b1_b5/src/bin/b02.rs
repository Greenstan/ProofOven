// Rust B2: Full FIPS 197 AES-128 From Scratch (GF(2^8) inv + NIST Appendix C.1)
use std::env;

const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36];

#[inline]
fn gf_mul(mut x: u8, mut y: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        if (y & 1) != 0 {
            p ^= x;
        }
        let hi = x & 0x80;
        x <<= 1;
        if hi != 0 {
            x ^= 0x1B;
        }
        y >>= 1;
    }
    p
}

fn gf_inv(a: u8) -> u8 {
    if a == 0 {
        return 0;
    }
    let (mut res, mut base, mut exp) = (1u8, a, 254u8);
    while exp > 0 {
        if (exp & 1) != 0 {
            res = gf_mul(res, base);
        }
        base = gf_mul(base, base);
        exp >>= 1;
    }
    res
}

#[inline]
fn sbox(x: u8) -> u8 {
    let b = gf_inv(x);
    b ^ b.rotate_left(1) ^ b.rotate_left(2) ^ b.rotate_left(3) ^ b.rotate_left(4) ^ 0x63
}

fn shift_rows(s: [u8; 16]) -> [u8; 16] {
    [
        s[0], s[5], s[10], s[15],
        s[4], s[9], s[14], s[3],
        s[8], s[13], s[2], s[7],
        s[12], s[1], s[6], s[11],
    ]
}

fn mix_columns(mut s: [u8; 16]) -> [u8; 16] {
    for c in 0..4 {
        let i = 4 * c;
        let (a0, a1, a2, a3) = (s[i], s[i + 1], s[i + 2], s[i + 3]);
        s[i] = gf_mul(2, a0) ^ gf_mul(3, a1) ^ a2 ^ a3;
        s[i + 1] = a0 ^ gf_mul(2, a1) ^ gf_mul(3, a2) ^ a3;
        s[i + 2] = a0 ^ a1 ^ gf_mul(2, a2) ^ gf_mul(3, a3);
        s[i + 3] = gf_mul(3, a0) ^ a1 ^ a2 ^ gf_mul(2, a3);
    }
    s
}

fn add_round_key(mut s: [u8; 16], rks: &[u8; 176], rnd: usize) -> [u8; 16] {
    let off = 16 * rnd;
    for i in 0..16 {
        s[i] ^= rks[off + i];
    }
    s
}

fn expand_key(key: [u8; 16]) -> [u8; 176] {
    let mut w = [0u8; 176];
    w[..16].copy_from_slice(&key);
    for i in 4..44 {
        let off = 4 * i;
        let (mut t0, mut t1, mut t2, mut t3) = (w[off - 4], w[off - 3], w[off - 2], w[off - 1]);
        if i % 4 == 0 {
            let n0 = sbox(t1) ^ RCON[(i / 4) - 1];
            let n1 = sbox(t2);
            let n2 = sbox(t3);
            let n3 = sbox(t0);
            t0 = n0;
            t1 = n1;
            t2 = n2;
            t3 = n3;
        }
        w[off] = w[off - 16] ^ t0;
        w[off + 1] = w[off - 15] ^ t1;
        w[off + 2] = w[off - 14] ^ t2;
        w[off + 3] = w[off - 13] ^ t3;
    }
    w
}

fn aes128_encrypt(pt: [u8; 16], key: [u8; 16]) -> [u8; 16] {
    let rks = expand_key(key);
    let mut st = add_round_key(pt, &rks, 0);
    for rnd in 1..10 {
        for b in &mut st {
            *b = sbox(*b);
        }
        st = add_round_key(mix_columns(shift_rows(st)), &rks, rnd);
    }
    for b in &mut st {
        *b = sbox(*b);
    }
    add_round_key(shift_rows(st), &rks, 10)
}

fn main() {
    let n: usize = env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    let pt = [
        0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
        0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
    ];
    let key = [
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
        0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
    ];
    let expected = [
        0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30,
        0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a,
    ];

    let mut state = pt;
    for i in 0..n {
        state = aes128_encrypt(state, key);
        if i == 0 {
            assert_eq!(state, expected);
        }
    }
    assert_ne!(state, pt);
}

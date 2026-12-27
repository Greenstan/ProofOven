// Rust W1: Caesar + Vigenere + 4-Round Feistel (from scratch)
use sha2::{Digest, Sha256};

fn alpha26_enc(s: &str) -> Vec<u8> {
    s.bytes()
        .filter(|b| b.is_ascii_alphabetic())
        .map(|b| b.to_ascii_uppercase() - b'A')
        .collect()
}

fn caesar_enc(pt: &[u8], k: u8) -> Vec<u8> {
    pt.iter().map(|&c| (c + k) % 26).collect()
}

fn caesar_dec(ct: &[u8], k: u8) -> Vec<u8> {
    ct.iter().map(|&c| (c + 26 - (k % 26)) % 26).collect()
}

fn vigenere_enc(pt: &[u8], key: &[u8]) -> Vec<u8> {
    let m = key.len();
    pt.iter().enumerate().map(|(i, &c)| (c + key[i % m]) % 26).collect()
}

fn vigenere_dec(ct: &[u8], key: &[u8]) -> Vec<u8> {
    let m = key.len();
    ct.iter()
        .enumerate()
        .map(|(i, &c)| (c + 26 - (key[i % m] % 26)) % 26)
        .collect()
}

fn xor8(a: [u8; 8], b: [u8; 8]) -> [u8; 8] {
    let mut out = [0u8; 8];
    for i in 0..8 {
        out[i] = a[i] ^ b[i];
    }
    out
}

fn f_round(x: [u8; 8], k: [u8; 8]) -> [u8; 8] {
    let mut h = Sha256::new();
    h.update(x);
    h.update(k);
    let d = h.finalize();
    d[..8].try_into().unwrap()
}

fn feistel_enc(mut l: [u8; 8], mut r: [u8; 8], keys: &[[u8; 8]]) -> ([u8; 8], [u8; 8]) {
    for &k in keys {
        let next_r = xor8(l, f_round(r, k));
        l = r;
        r = next_r;
    }
    (l, r)
}

fn feistel_dec(mut l: [u8; 8], mut r: [u8; 8], keys: &[[u8; 8]]) -> ([u8; 8], [u8; 8]) {
    for &k in keys.iter().rev() {
        let prev_l = xor8(r, f_round(l, k));
        r = l;
        l = prev_l;
    }
    (l, r)
}

fn main() {
    let pt = alpha26_enc("ATTACKATDAWNPROOFOVENBENCHMARK");
    let k_vig = alpha26_enc("LEMON");
    let ks = [
        [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08],
        [0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18],
        [0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28],
        [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38],
    ];
    let l0 = [0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF];
    let r0 = [0xFE, 0xDC, 0xBA, 0x98, 0x76, 0x54, 0x32, 0x10];
    for _ in 0..50 {
        assert_eq!(caesar_dec(&caesar_enc(&pt, 3), 3), pt);
        assert_eq!(vigenere_dec(&vigenere_enc(&pt, &k_vig), &k_vig), pt);
        let (cl, cr) = feistel_enc(l0, r0, &ks);
        let (dl, dr) = feistel_dec(cl, cr, &ks);
        assert_eq!((dl, dr), (l0, r0));
    }
}

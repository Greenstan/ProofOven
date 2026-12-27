// Rust B1: Classical Ciphers (Caesar + Vigenere + 4-Round Feistel from scratch)
use std::env;

const PT: [u8; 30] = [
    0, 19, 19, 0, 2, 10, 0, 19, 3, 0, 22, 13, 15, 17, 14,
    14, 5, 14, 21, 4, 13, 1, 4, 13, 2, 7, 12, 0, 17, 10,
];
const K_VIG: [u8; 5] = [11, 4, 12, 14, 13];
const KS: [u32; 4] = [0x01020304, 0x11121314, 0x21222324, 0x31323334];

fn caesar_enc(pt: &[u8], k: u8) -> Vec<u8> {
    pt.iter().map(|&c| (c + k) % 26).collect()
}

fn caesar_dec(ct: &[u8], k: u8) -> Vec<u8> {
    let s = 26 - (k % 26);
    ct.iter().map(|&c| (c + s) % 26).collect()
}

fn vigenere_enc(pt: &[u8], key: &[u8]) -> Vec<u8> {
    let m = key.len();
    pt.iter().enumerate().map(|(i, &c)| (c + key[i % m]) % 26).collect()
}

fn vigenere_dec(ct: &[u8], key: &[u8]) -> Vec<u8> {
    let m = key.len();
    ct.iter().enumerate().map(|(i, &c)| (c + 26 - (key[i % m] % 26)) % 26).collect()
}

#[inline]
fn f_round(x: u32, k: u32) -> u32 {
    let mut v = x ^ k;
    v = v.wrapping_add(v.rotate_left(7)) ^ v.rotate_left(13);
    v = v.wrapping_mul(0x045D9F3B);
    v ^ (v >> 16)
}

fn feistel_enc(mut l: u32, mut r: u32, keys: &[u32]) -> (u32, u32) {
    for &k in keys {
        let nr = l ^ f_round(r, k);
        l = r;
        r = nr;
    }
    (l, r)
}

fn feistel_dec(mut l: u32, mut r: u32, keys: &[u32]) -> (u32, u32) {
    for &k in keys.iter().rev() {
        let nl = r ^ f_round(l, k);
        r = l;
        l = nl;
    }
    (l, r)
}

fn main() {
    let n: usize = env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(50);
    let mut l: u32 = 0x01234567;
    let mut r: u32 = 0x89ABCDEF;

    for i in 0..n {
        let k = ((3 + i) % 26) as u8;
        let ct = caesar_enc(&PT, k);
        assert_eq!(caesar_dec(&ct, k).as_slice(), &PT);

        let kv = [
            ((K_VIG[0] as usize + i) % 26) as u8,
            K_VIG[1], K_VIG[2], K_VIG[3], K_VIG[4],
        ];
        let vct = vigenere_enc(&PT, &kv);
        assert_eq!(vigenere_dec(&vct, &kv).as_slice(), &PT);

        let (cl, cr) = feistel_enc(l, r, &KS);
        let (dl, dr) = feistel_dec(cl, cr, &KS);
        assert_eq!((dl, dr), (l, r));

        if i == 0 {
            assert_eq!((ct[0], ct[1], ct[29]), (3, 22, 13));
            assert_eq!((vct[0], vct[1], vct[2]), (11, 23, 5));
            assert_eq!((cl, cr), (0xCE79DD78, 0x52F73CB3));
        }
        l = cl ^ (ct[i % 30] as u32) ^ (vct[i % 30] as u32);
        r = cr;
    }
    assert_ne!(l | r, 0);
}

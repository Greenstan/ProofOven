// Rust W5: RustCrypto aes + sha2 + CRT (500x batch)
use aes::cipher::{generic_array::GenericArray, BlockEncrypt, KeyInit};
use aes::Aes128;
use sha2::{Digest, Sha256};

fn egcd(mut a: i64, mut b: i64) -> (i64, i64, i64) {
    let (mut old_s, mut s) = (1, 0);
    while b != 0 {
        let q = a / b;
        let nr = a - q * b;
        let ns = old_s - q * s;
        a = b; b = nr; old_s = s; s = ns;
    }
    (a, old_s, 0)
}

fn crt(pairs: &[(i64, i64)]) -> i64 {
    let big_m: i64 = pairs.iter().map(|(_, m)| *m).product();
    let mut acc = 0i64;
    for &(r, m) in pairs {
        let mi = big_m / m;
        let (_, inv, _) = egcd(mi % m, m);
        acc = (acc + r * mi * inv.rem_euclid(m)).rem_euclid(big_m);
    }
    acc
}

fn main() {
    let pt = [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff];
    let key = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f];
    let expected = [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a];
    for i in 0..500u64 {
        let cipher = Aes128::new(GenericArray::from_slice(&key));
        let mut block = GenericArray::clone_from_slice(&pt);
        cipher.encrypt_block(&mut block);
        assert_eq!(block.as_slice(), &expected);
        let mut h = Sha256::new();
        h.update(block.as_slice());
        h.update(i.to_be_bytes());
        assert_eq!(h.finalize().len(), 32);
        assert_eq!(crt(&[(2, 3), (3, 5), (2, 7)]), 23);
    }
}

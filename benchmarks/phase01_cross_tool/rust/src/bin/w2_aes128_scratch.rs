// Rust W2: From-Scratch AES-128 (NIST FIPS 197 Appendix C.1)
const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36];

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

fn sbox(x: u8) -> u8 {
    let b = gf_inv(x);
    b ^ b.rotate_left(1) ^ b.rotate_left(2) ^ b.rotate_left(3) ^ b.rotate_left(4) ^ 0x63
}

fn shift_rows(s: [[u8; 4]; 4]) -> [[u8; 4]; 4] {
    let mut out = [[0u8; 4]; 4];
    for c in 0..4 {
        for r in 0..4 {
            out[c][r] = s[(c + r) % 4][r];
        }
    }
    out
}

fn mix_col(col: [u8; 4]) -> [u8; 4] {
    [
        gf_mul(2, col[0]) ^ gf_mul(3, col[1]) ^ col[2] ^ col[3],
        col[0] ^ gf_mul(2, col[1]) ^ gf_mul(3, col[2]) ^ col[3],
        col[0] ^ col[1] ^ gf_mul(2, col[2]) ^ gf_mul(3, col[3]),
        gf_mul(3, col[0]) ^ col[1] ^ col[2] ^ gf_mul(2, col[3]),
    ]
}

fn add_rk(s: [[u8; 4]; 4], rk: [[u8; 4]; 4]) -> [[u8; 4]; 4] {
    let mut out = [[0u8; 4]; 4];
    for c in 0..4 {
        for r in 0..4 {
            out[c][r] = s[c][r] ^ rk[c][r];
        }
    }
    out
}

fn expand_key(key: [u8; 16]) -> [[[u8; 4]; 4]; 11] {
    let mut w = [[0u8; 4]; 44];
    for c in 0..4 {
        for r in 0..4 {
            w[c][r] = key[4 * c + r];
        }
    }
    for i in 4..44 {
        let mut t = w[i - 1];
        if i % 4 == 0 {
            t = [sbox(t[1]) ^ RCON[(i / 4) - 1], sbox(t[2]), sbox(t[3]), sbox(t[0])];
        }
        for r in 0..4 {
            w[i][r] = w[i - 4][r] ^ t[r];
        }
    }
    let mut rks = [[[0u8; 4]; 4]; 11];
    for rnd in 0..11 {
        for c in 0..4 {
            rks[rnd][c] = w[4 * rnd + c];
        }
    }
    rks
}

fn aes128_encrypt_scratch(pt: [u8; 16], key: [u8; 16]) -> [u8; 16] {
    let rks = expand_key(key);
    let mut st = [[0u8; 4]; 4];
    for c in 0..4 {
        for r in 0..4 {
            st[c][r] = pt[4 * c + r];
        }
    }
    st = add_rk(st, rks[0]);
    for rnd in 1..10 {
        for c in 0..4 {
            for r in 0..4 {
                st[c][r] = sbox(st[c][r]);
            }
        }
        st = shift_rows(st);
        for c in 0..4 {
            st[c] = mix_col(st[c]);
        }
        st = add_rk(st, rks[rnd]);
    }
    for c in 0..4 {
        for r in 0..4 {
            st[c][r] = sbox(st[c][r]);
        }
    }
    st = add_rk(shift_rows(st), rks[10]);
    let mut out = [0u8; 16];
    for i in 0..16 {
        out[i] = st[i / 4][i % 4];
    }
    out
}

fn main() {
    let pt = [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff];
    let key = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f];
    let expected = [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a];
    for _ in 0..5 {
        assert_eq!(aes128_encrypt_scratch(pt, key), expected);
    }
}

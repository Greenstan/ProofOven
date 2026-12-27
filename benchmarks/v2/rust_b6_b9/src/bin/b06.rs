//! Benchmark v2 B6: Native Rust FIPS 203 ML-KEM-768 (pure Rust NTT/INTT + Keccak-f[1600]).
//! Runs N rounds (default 5 or argv[1]) of KeyGen + Encaps + Decaps + shared-secret check.

use rand::RngCore;
use std::env;

const Q: i32 = 3329;
const POLY_N: usize = 256;
const K: usize = 3;
const ETA1: usize = 2;
const ETA2: usize = 2;
const DU: usize = 10;
const DV: usize = 4;

// --- Minimal FIPS 202 Keccak-f[1600] (SHA3-256, SHA3-512, SHAKE-128, SHAKE-256) ---
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

fn keccak_f1600(s: &mut [u64; 25]) {
    for &rc in &RC {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        }
        for x in 0..5 {
            let t = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                s[x + 5 * y] ^= t;
            }
        }
        let mut cur = s[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = s[j];
            s[j] = cur.rotate_left(RHO[i]);
            cur = tmp;
        }
        for y in 0..5 {
            let base = 5 * y;
            let t = [s[base], s[base + 1], s[base + 2], s[base + 3], s[base + 4]];
            for x in 0..5 {
                s[base + x] = t[x] ^ ((!t[(x + 1) % 5]) & t[(x + 2) % 5]);
            }
        }
        s[0] ^= rc;
    }
}

fn keccak_sponge(input: &[u8], rate: usize, delim: u8, out_len: usize) -> Vec<u8> {
    let mut state = [0u64; 25];
    let mut off = 0;
    while off + rate <= input.len() {
        for i in 0..(rate / 8) {
            let chunk: [u8; 8] = input[off + 8 * i..off + 8 * i + 8].try_into().unwrap();
            state[i] ^= u64::from_le_bytes(chunk);
        }
        keccak_f1600(&mut state);
        off += rate;
    }
    let mut block = [0u8; 200];
    let rem = input.len() - off;
    block[..rem].copy_from_slice(&input[off..]);
    block[rem] = delim;
    block[rate - 1] |= 0x80;
    for i in 0..(rate / 8) {
        let chunk: [u8; 8] = block[8 * i..8 * i + 8].try_into().unwrap();
        state[i] ^= u64::from_le_bytes(chunk);
    }
    keccak_f1600(&mut state);

    let mut out = Vec::with_capacity(out_len);
    while out.len() < out_len {
        let take = (out_len - out.len()).min(rate);
        let mut buf = [0u8; 200];
        for i in 0..(rate / 8) {
            buf[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
        }
        out.extend_from_slice(&buf[..take]);
        if out.len() < out_len {
            keccak_f1600(&mut state);
        }
    }
    out
}

fn sha3_256(data: &[u8]) -> [u8; 32] {
    keccak_sponge(data, 136, 0x06, 32).try_into().unwrap()
}

fn sha3_512(data: &[u8]) -> [u8; 64] {
    keccak_sponge(data, 72, 0x06, 64).try_into().unwrap()
}

fn shake128(data: &[u8], out_len: usize) -> Vec<u8> {
    keccak_sponge(data, 168, 0x1F, out_len)
}

fn shake256(data: &[u8], out_len: usize) -> Vec<u8> {
    keccak_sponge(data, 136, 0x1F, out_len)
}

// --- FIPS 203 Polynomial & NTT Arithmetic ---
type Poly = [i32; POLY_N];

fn mod_q(x: i32) -> i32 {
    let r = x % Q;
    if r < 0 { r + Q } else { r }
}

fn pow_mod_q(mut base: i32, mut exp: u32) -> i32 {
    let mut res = 1i32;
    base = mod_q(base);
    while exp > 0 {
        if exp & 1 == 1 {
            res = (res * base) % Q;
        }
        base = (base * base) % Q;
        exp >>= 1;
    }
    res
}

fn bit_rev7(mut x: usize) -> u32 {
    let mut r = 0u32;
    for _ in 0..7 {
        r = (r << 1) | ((x & 1) as u32);
        x >>= 1;
    }
    r
}

struct NttTables {
    zetas: [i32; 128],
    zetas_bm: [i32; 128],
    inv_128: i32,
}

impl NttTables {
    fn new() -> Self {
        let mut zetas = [0i32; 128];
        let mut zetas_bm = [0i32; 128];
        for i in 0..128 {
            let br = bit_rev7(i);
            zetas[i] = pow_mod_q(17, br);
            zetas_bm[i] = pow_mod_q(17, 2 * br + 1);
        }
        Self {
            zetas,
            zetas_bm,
            inv_128: pow_mod_q(128, (Q - 2) as u32),
        }
    }

    fn ntt(&self, f: &Poly) -> Poly {
        let mut a = *f;
        let mut k = 1usize;
        let mut len = 128usize;
        while len >= 2 {
            let mut start = 0;
            while start < POLY_N {
                let zeta = self.zetas[k];
                k += 1;
                for j in start..(start + len) {
                    let t = (zeta * a[j + len]) % Q;
                    a[j + len] = mod_q(a[j] - t);
                    a[j] = mod_q(a[j] + t);
                }
                start += 2 * len;
            }
            len >>= 1;
        }
        a
    }

    fn intt(&self, f: &Poly) -> Poly {
        let mut a = *f;
        let mut k = 127usize;
        let mut len = 2usize;
        while len <= 128 {
            let mut start = 0;
            while start < POLY_N {
                let zeta = self.zetas[k];
                k = k.saturating_sub(1);
                for j in start..(start + len) {
                    let t = a[j];
                    a[j] = mod_q(t + a[j + len]);
                    a[j + len] = mod_q(zeta * mod_q(a[j + len] - t));
                }
                start += 2 * len;
            }
            len <<= 1;
        }
        for c in &mut a {
            *c = (*c * self.inv_128) % Q;
        }
        a
    }

    fn ntt_mul(&self, a: &Poly, b: &Poly) -> Poly {
        let mut out = [0i32; POLY_N];
        for i in 0..128 {
            let g = self.zetas_bm[i];
            let (a0, a1) = (a[2 * i], a[2 * i + 1]);
            let (b0, b1) = (b[2 * i], b[2 * i + 1]);
            out[2 * i] = mod_q(a0 * b0 + ((a1 * b1) % Q) * g);
            out[2 * i + 1] = mod_q(a0 * b1 + a1 * b0);
        }
        out
    }
}

fn poly_add(a: &Poly, b: &Poly) -> Poly {
    let mut out = [0i32; POLY_N];
    for i in 0..POLY_N {
        out[i] = mod_q(a[i] + b[i]);
    }
    out
}

fn poly_sub(a: &Poly, b: &Poly) -> Poly {
    let mut out = [0i32; POLY_N];
    for i in 0..POLY_N {
        out[i] = mod_q(a[i] - b[i]);
    }
    out
}

fn sample_ntt(rho: &[u8; 32], j: u8, i: u8) -> Poly {
    let mut seed = [0u8; 34];
    seed[..32].copy_from_slice(rho);
    seed[32] = j;
    seed[33] = i;
    let stream = shake128(&seed, 840);
    let mut out = [0i32; POLY_N];
    let mut idx = 0usize;
    let mut pos = 0usize;
    while idx < POLY_N {
        let (b0, b1, b2) = (stream[pos] as i32, stream[pos + 1] as i32, stream[pos + 2] as i32);
        pos += 3;
        let d1 = b0 + 256 * (b1 & 0x0F);
        let d2 = (b1 >> 4) + 16 * b2;
        if d1 < Q {
            out[idx] = d1;
            idx += 1;
        }
        if d2 < Q && idx < POLY_N {
            out[idx] = d2;
            idx += 1;
        }
    }
    out
}

fn sample_cbd(eta: usize, seed: &[u8; 32], nonce: u8) -> Poly {
    let mut inp = [0u8; 33];
    inp[..32].copy_from_slice(seed);
    inp[32] = nonce;
    let bytes = shake256(&inp, 64 * eta);
    let mut out = [0i32; POLY_N];
    let mut bit_pos = 0usize;
    for c in &mut out {
        let mut a = 0i32;
        for _ in 0..eta {
            a += ((bytes[bit_pos / 8] >> (bit_pos % 8)) & 1) as i32;
            bit_pos += 1;
        }
        let mut b = 0i32;
        for _ in 0..eta {
            b += ((bytes[bit_pos / 8] >> (bit_pos % 8)) & 1) as i32;
            bit_pos += 1;
        }
        *c = mod_q(a - b);
    }
    out
}

fn compress(x: i32, d: usize) -> i32 {
    (((x << d) + Q / 2) / Q) & ((1 << d) - 1)
}

fn decompress(y: i32, d: usize) -> i32 {
    ((y * Q) + (1 << (d - 1))) >> d
}

fn byte_encode(poly: &Poly, d: usize) -> Vec<u8> {
    let mut out = vec![0u8; 32 * d];
    let mut bit_pos = 0usize;
    for &c in poly {
        let mut v = c as u32;
        for _ in 0..d {
            if (v & 1) != 0 {
                out[bit_pos / 8] |= 1u8 << (bit_pos % 8);
            }
            v >>= 1;
            bit_pos += 1;
        }
    }
    out
}

fn byte_decode(data: &[u8], d: usize) -> Poly {
    let mut out = [0i32; POLY_N];
    let mut bit_pos = 0usize;
    for c in &mut out {
        let mut v = 0i32;
        for b in 0..d {
            let bit = ((data[bit_pos / 8] >> (bit_pos % 8)) & 1) as i32;
            v |= bit << b;
            bit_pos += 1;
        }
        *c = if d == 12 { v % Q } else { v };
    }
    out
}

fn kpke_keygen(tbl: &NttTables, d_seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    let mut inp = [0u8; 33];
    inp[..32].copy_from_slice(d_seed);
    inp[32] = K as u8;
    let g = sha3_512(&inp);
    let rho: [u8; 32] = g[..32].try_into().unwrap();
    let sigma: [u8; 32] = g[32..].try_into().unwrap();

    let mut s_hat = [[0i32; POLY_N]; K];
    let mut e_hat = [[0i32; POLY_N]; K];
    for i in 0..K {
        s_hat[i] = tbl.ntt(&sample_cbd(ETA1, &sigma, i as u8));
        e_hat[i] = tbl.ntt(&sample_cbd(ETA1, &sigma, (K + i) as u8));
    }

    let mut ek = Vec::with_capacity(384 * K + 32);
    let mut dk = Vec::with_capacity(384 * K);
    for i in 0..K {
        let mut acc = e_hat[i];
        for j in 0..K {
            let a_ij = sample_ntt(&rho, j as u8, i as u8);
            acc = poly_add(&acc, &tbl.ntt_mul(&a_ij, &s_hat[j]));
        }
        ek.extend_from_slice(&byte_encode(&acc, 12));
        dk.extend_from_slice(&byte_encode(&s_hat[i], 12));
    }
    ek.extend_from_slice(&rho);
    (ek, dk)
}

fn kpke_encrypt(tbl: &NttTables, ek: &[u8], m: &[u8; 32], r_seed: &[u8; 32]) -> Vec<u8> {
    let mut t_hat = [[0i32; POLY_N]; K];
    for i in 0..K {
        t_hat[i] = byte_decode(&ek[384 * i..384 * (i + 1)], 12);
    }
    let rho: [u8; 32] = ek[384 * K..384 * K + 32].try_into().unwrap();

    let mut r_hat = [[0i32; POLY_N]; K];
    let mut e1 = [[0i32; POLY_N]; K];
    for i in 0..K {
        r_hat[i] = tbl.ntt(&sample_cbd(ETA1, r_seed, i as u8));
        e1[i] = sample_cbd(ETA2, r_seed, (K + i) as u8);
    }
    let e2 = sample_cbd(ETA2, r_seed, (2 * K) as u8);

    let mut ct = Vec::with_capacity(32 * DU * K + 32 * DV);
    for i in 0..K {
        let mut acc = [0i32; POLY_N];
        for j in 0..K {
            let a_ji = sample_ntt(&rho, i as u8, j as u8);
            acc = poly_add(&acc, &tbl.ntt_mul(&a_ji, &r_hat[j]));
        }
        let u_i = poly_add(&tbl.intt(&acc), &e1[i]);
        let mut comp = [0i32; POLY_N];
        for idx in 0..POLY_N {
            comp[idx] = compress(u_i[idx], DU);
        }
        ct.extend_from_slice(&byte_encode(&comp, DU));
    }

    let mut v_ntt = [0i32; POLY_N];
    for i in 0..K {
        v_ntt = poly_add(&v_ntt, &tbl.ntt_mul(&t_hat[i], &r_hat[i]));
    }
    let m_bits = byte_decode(m, 1);
    let mut mu = [0i32; POLY_N];
    for idx in 0..POLY_N {
        mu[idx] = decompress(m_bits[idx], 1);
    }
    let v = poly_add(&poly_add(&tbl.intt(&v_ntt), &e2), &mu);
    let mut v_comp = [0i32; POLY_N];
    for idx in 0..POLY_N {
        v_comp[idx] = compress(v[idx], DV);
    }
    ct.extend_from_slice(&byte_encode(&v_comp, DV));
    ct
}

fn kpke_decrypt(tbl: &NttTables, dk: &[u8], ct: &[u8]) -> [u8; 32] {
    let mut s_hat = [[0i32; POLY_N]; K];
    for i in 0..K {
        s_hat[i] = byte_decode(&dk[384 * i..384 * (i + 1)], 12);
    }
    let mut su = [0i32; POLY_N];
    for i in 0..K {
        let dec = byte_decode(&ct[32 * DU * i..32 * DU * (i + 1)], DU);
        let mut u_i = [0i32; POLY_N];
        for idx in 0..POLY_N {
            u_i[idx] = decompress(dec[idx], DU);
        }
        su = poly_add(&su, &tbl.ntt_mul(&s_hat[i], &tbl.ntt(&u_i)));
    }
    let v_dec = byte_decode(&ct[32 * DU * K..], DV);
    let mut v = [0i32; POLY_N];
    for idx in 0..POLY_N {
        v[idx] = decompress(v_dec[idx], DV);
    }
    let w = poly_sub(&v, &tbl.intt(&su));
    let mut bits = [0i32; POLY_N];
    for idx in 0..POLY_N {
        bits[idx] = compress(w[idx], 1);
    }
    byte_encode(&bits, 1).try_into().unwrap()
}

fn mlkem768_keygen(tbl: &NttTables) -> (Vec<u8>, Vec<u8>) {
    let mut rng = rand::thread_rng();
    let mut d_seed = [0u8; 32];
    let mut z = [0u8; 32];
    rng.fill_bytes(&mut d_seed);
    rng.fill_bytes(&mut z);
    let (ek, dk_pke) = kpke_keygen(tbl, &d_seed);
    let h_ek = sha3_256(&ek);
    let mut dk = Vec::with_capacity(dk_pke.len() + ek.len() + 64);
    dk.extend_from_slice(&dk_pke);
    dk.extend_from_slice(&ek);
    dk.extend_from_slice(&h_ek);
    dk.extend_from_slice(&z);
    (ek, dk)
}

fn mlkem768_encaps(tbl: &NttTables, ek: &[u8]) -> (Vec<u8>, [u8; 32]) {
    let mut rng = rand::thread_rng();
    let mut m = [0u8; 32];
    rng.fill_bytes(&mut m);
    let h_ek = sha3_256(ek);
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(&m);
    buf[32..].copy_from_slice(&h_ek);
    let g = sha3_512(&buf);
    let k_bar: [u8; 32] = g[..32].try_into().unwrap();
    let r_seed: [u8; 32] = g[32..].try_into().unwrap();
    let ct = kpke_encrypt(tbl, ek, &m, &r_seed);
    (ct, k_bar)
}

fn mlkem768_decaps(tbl: &NttTables, dk: &[u8], ct: &[u8]) -> [u8; 32] {
    let pke_len = 384 * K;
    let ek_len = 384 * K + 32;
    let dk_pke = &dk[..pke_len];
    let ek = &dk[pke_len..pke_len + ek_len];
    let h_ek = &dk[pke_len + ek_len..pke_len + ek_len + 32];
    let z = &dk[pke_len + ek_len + 32..pke_len + ek_len + 64];

    let m_prime = kpke_decrypt(tbl, dk_pke, ct);
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(&m_prime);
    buf[32..].copy_from_slice(h_ek);
    let g = sha3_512(&buf);
    let k_prime: [u8; 32] = g[..32].try_into().unwrap();
    let r_prime: [u8; 32] = g[32..].try_into().unwrap();

    let mut rej_in = Vec::with_capacity(32 + ct.len());
    rej_in.extend_from_slice(z);
    rej_in.extend_from_slice(ct);
    let k_reject: [u8; 32] = shake256(&rej_in, 32).try_into().unwrap();
    let ct_prime = kpke_encrypt(tbl, ek, &m_prime, &r_prime);
    if ct == ct_prime.as_slice() { k_prime } else { k_reject }
}

fn main() {
    let n: usize = env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(5);
    let tbl = NttTables::new();
    for _ in 0..n {
        let (ek, dk) = mlkem768_keygen(&tbl);
        let (ct, ss_enc) = mlkem768_encaps(&tbl, &ek);
        let ss_dec = mlkem768_decaps(&tbl, &dk, &ct);
        assert_eq!(ss_enc, ss_dec);
        assert_eq!(ss_enc.len(), 32);
    }
}

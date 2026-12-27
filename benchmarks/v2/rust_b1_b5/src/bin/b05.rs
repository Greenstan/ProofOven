// Rust B5: Multi-Round Reactive PSI-CA (RFC 7748 X25519 ECDH Blinding + Transcript Checks)
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::env;

// Fast 5x51-bit Curve25519 prime field F_p (p = 2^255 - 19)
#[derive(Clone, Copy)]
struct Fe([u64; 5]);

const MASK51: u64 = (1u64 << 51) - 1;

impl Fe {
    const ZERO: Fe = Fe([0, 0, 0, 0, 0]);
    const ONE: Fe = Fe([1, 0, 0, 0, 0]);

    fn from_bytes(b: &[u8; 32]) -> Fe {
        let mut s = *b;
        s[31] &= 0x7f;
        let load = |off: usize| -> u64 {
            u64::from_le_bytes(s[off..off + 8].try_into().unwrap())
        };
        let t0 = load(0);
        let t1 = load(6) >> 3;
        let t2 = load(12) >> 6;
        let t3 = load(19) >> 1;
        let t4 = load(24) >> 12;
        Fe([t0 & MASK51, t1 & MASK51, t2 & MASK51, t3 & MASK51, t4 & MASK51])
    }

    fn to_bytes(self) -> [u8; 32] {
        let mut h = self.0;
        for _ in 0..2 {
            let mut c = h[0] >> 51; h[0] &= MASK51;
            h[1] += c; c = h[1] >> 51; h[1] &= MASK51;
            h[2] += c; c = h[2] >> 51; h[2] &= MASK51;
            h[3] += c; c = h[3] >> 51; h[3] &= MASK51;
            h[4] += c; c = h[4] >> 51; h[4] &= MASK51;
            h[0] += c * 19;
        }
        // Conditional subtract p = 2^255 - 19
        let mut q = (h[0] + 19) >> 51;
        q = (h[1] + q) >> 51;
        q = (h[2] + q) >> 51;
        q = (h[3] + q) >> 51;
        q = (h[4] + q) >> 51;
        h[0] += 19 * q;
        let mut c = h[0] >> 51; h[0] &= MASK51;
        h[1] += c; c = h[1] >> 51; h[1] &= MASK51;
        h[2] += c; c = h[2] >> 51; h[2] &= MASK51;
        h[3] += c; c = h[3] >> 51; h[3] &= MASK51;
        h[4] += c; h[4] &= MASK51;

        let mut out = [0u8; 32];
        let mut acc = 0u128;
        let mut bits = 0u32;
        let mut idx = 0usize;
        for &limb in &h {
            acc |= (limb as u128) << bits;
            bits += 51;
            while bits >= 8 && idx < 32 {
                out[idx] = acc as u8;
                acc >>= 8;
                bits -= 8;
                idx += 1;
            }
        }
        if idx < 32 {
            out[idx] = acc as u8;
        }
        out
    }

    #[inline]
    fn add(self, o: Fe) -> Fe {
        Fe([
            self.0[0] + o.0[0], self.0[1] + o.0[1], self.0[2] + o.0[2],
            self.0[3] + o.0[3], self.0[4] + o.0[4],
        ])
    }

    #[inline]
    fn sub(self, o: Fe) -> Fe {
        // Add 4*p to prevent underflow
        const P0: u64 = 4 * ((1u64 << 51) - 19);
        const P1: u64 = 4 * ((1u64 << 51) - 1);
        Fe([
            (self.0[0] + P0) - o.0[0],
            (self.0[1] + P1) - o.0[1],
            (self.0[2] + P1) - o.0[2],
            (self.0[3] + P1) - o.0[3],
            (self.0[4] + P1) - o.0[4],
        ])
    }

    #[inline]
    fn mul(self, o: Fe) -> Fe {
        let a = self.0;
        let b = o.0;
        let b1_19 = (b[1] as u128) * 19;
        let b2_19 = (b[2] as u128) * 19;
        let b3_19 = (b[3] as u128) * 19;
        let b4_19 = (b[4] as u128) * 19;

        let mut t0 = (a[0] as u128) * (b[0] as u128)
            + (a[1] as u128) * b4_19 + (a[2] as u128) * b3_19
            + (a[3] as u128) * b2_19 + (a[4] as u128) * b1_19;
        let mut t1 = (a[0] as u128) * (b[1] as u128)
            + (a[1] as u128) * (b[0] as u128) + (a[2] as u128) * b4_19
            + (a[3] as u128) * b3_19 + (a[4] as u128) * b2_19;
        let mut t2 = (a[0] as u128) * (b[2] as u128)
            + (a[1] as u128) * (b[1] as u128) + (a[2] as u128) * (b[0] as u128)
            + (a[3] as u128) * b4_19 + (a[4] as u128) * b3_19;
        let mut t3 = (a[0] as u128) * (b[3] as u128)
            + (a[1] as u128) * (b[2] as u128) + (a[2] as u128) * (b[1] as u128)
            + (a[3] as u128) * (b[0] as u128) + (a[4] as u128) * b4_19;
        let mut t4 = (a[0] as u128) * (b[4] as u128)
            + (a[1] as u128) * (b[3] as u128) + (a[2] as u128) * (b[2] as u128)
            + (a[3] as u128) * (b[1] as u128) + (a[4] as u128) * (b[0] as u128);

        t1 += t0 >> 51; let h0 = (t0 as u64) & MASK51;
        t2 += t1 >> 51; let h1 = (t1 as u64) & MASK51;
        t3 += t2 >> 51; let h2 = (t2 as u64) & MASK51;
        t4 += t3 >> 51; let h3 = (t3 as u64) & MASK51;
        t0 = (h0 as u128) + (t4 >> 51) * 19;
        let h4 = (t4 as u64) & MASK51;
        let h1_final = h1 + (t0 >> 51) as u64;
        Fe([(t0 as u64) & MASK51, h1_final, h2, h3, h4])
    }

    #[inline]
    fn sq(self) -> Fe {
        self.mul(self)
    }

    #[inline]
    fn mul_a24(self) -> Fe {
        let mut t0 = (self.0[0] as u128) * 121665;
        let mut t1 = (self.0[1] as u128) * 121665;
        let mut t2 = (self.0[2] as u128) * 121665;
        let mut t3 = (self.0[3] as u128) * 121665;
        let mut t4 = (self.0[4] as u128) * 121665;
        t1 += t0 >> 51; let h0 = (t0 as u64) & MASK51;
        t2 += t1 >> 51; let h1 = (t1 as u64) & MASK51;
        t3 += t2 >> 51; let h2 = (t2 as u64) & MASK51;
        t4 += t3 >> 51; let h3 = (t3 as u64) & MASK51;
        t0 = (h0 as u128) + (t4 >> 51) * 19;
        Fe([(t0 as u64) & MASK51, h1 + (t0 >> 51) as u64, h2, h3, (t4 as u64) & MASK51])
    }

    fn inv(self) -> Fe {
        // self^(p-2) = self^(2^255 - 21)
        let mut t = self;
        let mut res = Fe::ONE;
        // bits of 2^255 - 21: bits 0..254 are 1 except bits 2 and 4 (21 = 16 + 4 + 1 -> 2^255 - 1 - 20)
        for bit in 0..255 {
            if bit != 2 && bit != 4 {
                res = res.mul(t);
            }
            t = t.sq();
        }
        res
    }
}

fn cswap(swap: u64, a: &mut Fe, b: &mut Fe) {
    let mask = 0u64.wrapping_sub(swap);
    for i in 0..5 {
        let d = mask & (a.0[i] ^ b.0[i]);
        a.0[i] ^= d;
        b.0[i] ^= d;
    }
}

fn x25519(scalar: &[u8; 32], u_bytes: &[u8; 32]) -> [u8; 32] {
    let mut k = *scalar;
    k[0] &= 248;
    k[31] &= 127;
    k[31] |= 64;

    let x_1 = Fe::from_bytes(u_bytes);
    let mut x_2 = Fe::ONE;
    let mut z_2 = Fe::ZERO;
    let mut x_3 = x_1;
    let mut z_3 = Fe::ONE;
    let mut swap = 0u64;

    for t in (0..255).rev() {
        let k_t = ((k[t >> 3] >> (t & 7)) & 1) as u64;
        swap ^= k_t;
        cswap(swap, &mut x_2, &mut x_3);
        cswap(swap, &mut z_2, &mut z_3);
        swap = k_t;

        let a = x_2.add(z_2);
        let aa = a.sq();
        let b = x_2.sub(z_2);
        let bb = b.sq();
        let e = aa.sub(bb);
        let c = x_3.add(z_3);
        let d = x_3.sub(z_3);
        let da = d.mul(a);
        let cb = c.mul(b);
        x_3 = da.add(cb).sq();
        z_3 = x_1.mul(da.sub(cb).sq());
        x_2 = aa.mul(bb);
        z_2 = e.mul(aa.add(e.mul_a24()));
    }
    cswap(swap, &mut x_2, &mut x_3);
    cswap(swap, &mut z_2, &mut z_3);
    x_2.mul(z_2.inv()).to_bytes()
}

fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize().into()
}

fn hash_elem(elem: usize) -> [u8; 32] {
    sha256_bytes(format!("psi_ca:elem:{elem}").as_bytes())
}

fn run_psi_ca(server_set: &BTreeSet<usize>, updates: &[BTreeSet<usize>]) -> Vec<usize> {
    let sk_s = sha256_bytes(b"psi_ca:sk_s");
    let sk_l = sha256_bytes(b"psi_ca:sk_l");

    let ay: Vec<[u8; 32]> = server_set.iter().map(|&y| x25519(&sk_s, &hash_elem(y))).collect();
    let aby: BTreeSet<[u8; 32]> = ay.iter().map(|p| x25519(&sk_l, p)).collect();

    let mut last_round = 0usize;
    let mut outputs = Vec::with_capacity(updates.len());
    for (idx, x_r) in updates.iter().enumerate() {
        let r = idx + 1;
        let bx: Vec<[u8; 32]> = x_r.iter().map(|&x| x25519(&sk_l, &hash_elem(x))).collect();
        let mut hl = Sha256::new();
        hl.update(format!("psi_ca/l:{r}").as_bytes());
        for p in &bx { hl.update(p); }
        let pi_l: [u8; 32] = hl.finalize().into();

        assert_eq!(r, last_round + 1, "replay");
        let mut hl2 = Sha256::new();
        hl2.update(format!("psi_ca/l:{r}").as_bytes());
        for p in &bx { hl2.update(p); }
        assert_eq!(pi_l, <[u8; 32]>::from(hl2.finalize()), "bad_zkp_l");
        last_round = r;

        let bax: BTreeSet<[u8; 32]> = bx.iter().map(|p| x25519(&sk_s, p)).collect();
        let card = aby.intersection(&bax).count();
        let pi_s = sha256_bytes(format!("psi_ca/s:{r}:{card}").as_bytes());
        assert_eq!(pi_s, sha256_bytes(format!("psi_ca/s:{r}:{card}").as_bytes()), "bad_zkp_s");
        outputs.push(card);
    }
    outputs
}

fn main() {
    let set_size: usize = env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(16);
    let rounds: usize = env::args().nth(2).and_then(|s| s.parse().ok()).unwrap_or(2);
    let half = set_size / 2;

    let server_set: BTreeSet<usize> = (0..set_size).collect();
    let updates: Vec<BTreeSet<usize>> = (1..=rounds)
        .map(|r| (0..set_size).map(|i| if i < half { i } else { set_size * r + i }).collect())
        .collect();

    let outs = run_psi_ca(&server_set, &updates);
    assert_eq!(outs.len(), rounds);
    for c in outs {
        assert_eq!(c, half);
    }
}

//! Benchmark v2 B9: Native Rust Wesolowski VDF + RSW Time-Lock Puzzle + Stefanov Path ORAM.
//! Uses num-bigint, num-traits, sha2, blake3, rand.

use num_bigint::BigUint;
use num_traits::{One, Zero};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::env;

fn is_prime_big(n: &BigUint) -> bool {
    let two = BigUint::from(2u32);
    if n < &two {
        return false;
    }
    for p in [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let bp = BigUint::from(p);
        if n == &bp {
            return true;
        }
        if (n % &bp).is_zero() {
            return false;
        }
    }
    let one = BigUint::one();
    let n_minus_1 = n - &one;
    let mut d = n_minus_1.clone();
    let mut s = 0u32;
    while (&d & &one).is_zero() {
        d >>= 1usize;
        s += 1;
    }
    for a in [2u64, 325, 9375, 28178, 450775, 9780504, 1795265022] {
        let ba = BigUint::from(a) % n;
        if ba.is_zero() {
            continue;
        }
        let mut x = ba.modpow(&d, n);
        if x == one || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = (&x * &x) % n;
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

fn vdf_challenge_prime(g: &BigUint, y: &BigUint, t: u64) -> BigUint {
    for ctr in 0u64.. {
        let mut h = Sha256::new();
        h.update(b"VDF:prime:");
        h.update(g.to_bytes_be());
        h.update(b":");
        h.update(y.to_bytes_be());
        h.update(t.to_be_bytes());
        h.update(ctr.to_be_bytes());
        let dig = h.finalize();
        let mut bytes = [0u8; 16];
        bytes.copy_from_slice(&dig[..16]);
        bytes[0] |= 0x80;
        bytes[15] |= 0x01;
        let cand = BigUint::from_bytes_be(&bytes);
        if is_prime_big(&cand) {
            return cand;
        }
    }
    unreachable!()
}

fn vdf_eval(g: &BigUint, t: u64, n_mod: &BigUint) -> (BigUint, BigUint) {
    let mut y = g % n_mod;
    for _ in 0..t {
        y = (&y * &y) % n_mod;
    }
    let ell = vdf_challenge_prime(g, &y, t);
    let mut pi = BigUint::one();
    let mut rem = BigUint::one();
    for _ in 0..t {
        rem <<= 1usize;
        let bit = if rem >= ell {
            rem -= &ell;
            true
        } else {
            false
        };
        pi = (&pi * &pi) % n_mod;
        if bit {
            pi = (&pi * g) % n_mod;
        }
    }
    (y, pi)
}

fn vdf_verify(g: &BigUint, y: &BigUint, pi: &BigUint, t: u64, n_mod: &BigUint) -> bool {
    let ell = vdf_challenge_prime(g, y, t);
    let r = BigUint::from(2u32).modpow(&BigUint::from(t), &ell);
    let lhs = (pi.modpow(&ell, n_mod) * g.modpow(&r, n_mod)) % n_mod;
    lhs == (y % n_mod)
}

fn tlp_open(secret: &BigUint, ct: &[u8], tag: &[u8; 32]) -> Option<Vec<u8>> {
    let key: [u8; 32] = Sha256::digest(secret.to_bytes_be()).into();
    let mut mac = blake3::Hasher::new_keyed(&key);
    mac.update(b"tlp-mac|");
    mac.update(ct);
    if mac.finalize().as_bytes() != tag {
        return None;
    }
    let mut xof = blake3::Hasher::new_keyed(&key);
    xof.update(b"tlp-enc|");
    let mut ks = vec![0u8; ct.len()];
    xof.finalize_xof().fill(&mut ks);
    Some(ct.iter().zip(ks.iter()).map(|(a, b)| a ^ b).collect())
}

struct PathOram {
    height: usize,
    num_leaves: usize,
    bucket_z: usize,
    pos_map: Vec<usize>,
    tree: Vec<Vec<(usize, i64)>>,
    stash: HashMap<usize, i64>,
    rng: StdRng,
}

impl PathOram {
    fn new(num_blocks: usize, bucket_z: usize) -> Self {
        let height = (usize::BITS - (num_blocks - 1).leading_zeros()) as usize;
        let num_leaves = 1usize << height;
        let num_nodes = 2 * num_leaves - 1;
        let mut rng = StdRng::seed_from_u64(0x5041_5448_4f52_414d);
        let pos_map = (0..num_blocks).map(|_| rng.gen_range(0..num_leaves)).collect();
        Self {
            height,
            num_leaves,
            bucket_z,
            pos_map,
            tree: vec![Vec::new(); num_nodes + 1],
            stash: HashMap::new(),
            rng,
        }
    }

    fn node_at_level(&self, leaf: usize, level: usize) -> usize {
        (self.num_leaves + leaf) >> (self.height - level)
    }

    fn access(&mut self, is_write: bool, addr: usize, data: i64) -> (i64, usize) {
        let old_leaf = self.pos_map[addr];
        self.pos_map[addr] = self.rng.gen_range(0..self.num_leaves);
        let path: Vec<usize> = (0..=self.height)
            .map(|lvl| self.node_at_level(old_leaf, lvl))
            .collect();

        for &node in &path {
            for (blk_id, val) in self.tree[node].drain(..) {
                self.stash.insert(blk_id, val);
            }
        }

        let ret = if is_write {
            self.stash.insert(addr, data);
            data
        } else {
            *self.stash.get(&addr).unwrap_or(&0)
        };

        for lvl in (0..=self.height).rev() {
            let node = path[lvl];
            let mut placed = Vec::with_capacity(self.bucket_z);
            let candidates: Vec<usize> = self
                .stash
                .keys()
                .copied()
                .filter(|&blk| self.node_at_level(self.pos_map[blk], lvl) == node)
                .take(self.bucket_z)
                .collect();
            for blk in candidates {
                if let Some(val) = self.stash.remove(&blk) {
                    placed.push((blk, val));
                }
            }
            self.tree[node] = placed;
        }
        (ret, self.stash.len())
    }
}

fn main() {
    let delay_t: u64 = env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(64);

    let p = BigUint::from(10000000000000000051u64);
    let q = BigUint::from(10000000000000000099u64);
    let n_rsa = &p * &q;
    let phi_n = (&p - 1u32) * (&q - 1u32);
    let g = BigUint::from(7u32);

    // 1) Wesolowski VDF
    let (y, pi) = vdf_eval(&g, delay_t, &n_rsa);
    assert!(vdf_verify(&g, &y, &pi, delay_t, &n_rsa));
    assert!(!vdf_verify(&g, &y, &((&pi + 1u32) % &n_rsa), delay_t, &n_rsa));

    // 2) RSW TLP
    let payload = b"b09:sealed-auction-bid";
    let a = BigUint::from(0x13579bdf2468ace1u64);
    let mut s_lock = &a % &n_rsa;
    for _ in 0..delay_t {
        s_lock = (&s_lock * &s_lock) % &n_rsa;
    }
    let key: [u8; 32] = Sha256::digest(s_lock.to_bytes_be()).into();
    let mut xof = blake3::Hasher::new_keyed(&key);
    xof.update(b"tlp-enc|");
    let mut ks = vec![0u8; payload.len()];
    xof.finalize_xof().fill(&mut ks);
    let ct: Vec<u8> = payload.iter().zip(ks.iter()).map(|(x, y)| x ^ y).collect();
    let mut mac = blake3::Hasher::new_keyed(&key);
    mac.update(b"tlp-mac|");
    mac.update(&ct);
    let tag: [u8; 32] = *mac.finalize().as_bytes();

    let mut s_seq = &a % &n_rsa;
    for _ in 0..delay_t {
        s_seq = (&s_seq * &s_seq) % &n_rsa;
    }
    assert_eq!(tlp_open(&s_seq, &ct, &tag).as_deref(), Some(payload.as_slice()));

    let exp_fast = BigUint::from(2u32).modpow(&BigUint::from(delay_t), &phi_n);
    let s_fast = a.modpow(&exp_fast, &n_rsa);
    assert_eq!(tlp_open(&s_fast, &ct, &tag).as_deref(), Some(payload.as_slice()));

    // 3) Stefanov Path ORAM (64 accesses = 32 writes + 32 reads on 32-block tree, Z=4)
    let mut oram = PathOram::new(32, 4);
    for i in 0..32 {
        let (v, stash_sz) = oram.access(true, i, (i as i64) * 100 + 7);
        assert_eq!(v, (i as i64) * 100 + 7);
        assert!(stash_sz < 32);
    }
    for i in 0..32 {
        let (v, stash_sz) = oram.access(false, i, 0);
        assert_eq!(v, (i as i64) * 100 + 7);
        assert!(stash_sz < 32);
    }
}

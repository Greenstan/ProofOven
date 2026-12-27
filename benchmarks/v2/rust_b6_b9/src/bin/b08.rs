//! Benchmark v2 B8: Native Rust Frontier Research Primitives:
//!   1. PLBE Traitor Tracing (setup, keygen, encrypt_index, decrypt, trace_keys)
//!   2. NNL01 Complete Subtree Broadcast Encryption
//!   3. ABDP15 DDH Inner-Product Functional Encryption over BLS12-381 G1 (BSGS decrypt)

use ark_bls12_381::{Fr, G1Projective};
use ark_ec::{CurveGroup, PrimeGroup};
use ark_ff::{BigInteger, PrimeField, UniformRand, Zero};
use rand::RngCore;
use std::collections::{HashMap, HashSet};
use std::env;

fn g1_bytes(p: G1Projective) -> Vec<u8> {
    let aff = p.into_affine();
    if aff.infinity {
        return vec![0u8; 49];
    }
    let mut out = Vec::with_capacity(96);
    out.extend_from_slice(&aff.x.into_bigint().to_bytes_le());
    out.extend_from_slice(&aff.y.into_bigint().to_bytes_le());
    out
}

fn sym_enc(key: &[u8; 32], aad: &[u8], pt: &[u8]) -> (Vec<u8>, [u8; 32]) {
    let mut hasher = blake3::Hasher::new_keyed(key);
    hasher.update(b"enc|");
    hasher.update(aad);
    let mut ks = vec![0u8; pt.len()];
    hasher.finalize_xof().fill(&mut ks);
    let ct: Vec<u8> = pt.iter().zip(ks.iter()).map(|(a, b)| a ^ b).collect();

    let mut mac = blake3::Hasher::new_keyed(key);
    mac.update(b"mac|");
    mac.update(aad);
    mac.update(&ct);
    (ct, *mac.finalize().as_bytes())
}

fn sym_dec(key: &[u8; 32], aad: &[u8], ct: &[u8], tag: &[u8; 32]) -> Option<Vec<u8>> {
    let mut mac = blake3::Hasher::new_keyed(key);
    mac.update(b"mac|");
    mac.update(aad);
    mac.update(ct);
    if mac.finalize().as_bytes() != tag {
        return None;
    }
    let mut hasher = blake3::Hasher::new_keyed(key);
    hasher.update(b"enc|");
    hasher.update(aad);
    let mut ks = vec![0u8; ct.len()];
    hasher.finalize_xof().fill(&mut ks);
    Some(ct.iter().zip(ks.iter()).map(|(a, b)| a ^ b).collect())
}

// --- 1. PLBE Traitor Tracing ---
struct TtCiphertext {
    c0: G1Projective,
    slots: Vec<[u8; 32]>,
    ct: Vec<u8>,
    tag: [u8; 32],
}

fn tt_encrypt_index(pk: &[G1Projective], msg: &[u8], cutoff: usize) -> TtCiphertext {
    let mut rng = rand::thread_rng();
    let g = G1Projective::generator();
    let mut dek = [0u8; 32];
    rng.fill_bytes(&mut dek);
    let r = Fr::rand(&mut rng);
    let c0 = g * r;
    let mut slots = Vec::with_capacity(pk.len());
    for (i, pk_u) in pk.iter().enumerate() {
        let uid = i + 1;
        if uid >= cutoff {
            let shared = *pk_u * r;
            let mut h = blake3::Hasher::new();
            h.update(&g1_bytes(shared));
            h.update(&(uid as u32).to_be_bytes());
            let mask = h.finalize();
            let mut slot = [0u8; 32];
            for k in 0..32 {
                slot[k] = dek[k] ^ mask.as_bytes()[k];
            }
            slots.push(slot);
        } else {
            let mut rnd = [0u8; 32];
            rng.fill_bytes(&mut rnd);
            slots.push(rnd);
        }
    }
    let (ct, tag) = sym_enc(&dek, b"PLBE-TT", msg);
    TtCiphertext { c0, slots, ct, tag }
}

fn tt_decrypt(uid: usize, sk_u: Fr, ct: &TtCiphertext) -> Option<Vec<u8>> {
    let shared = ct.c0 * sk_u;
    let mut h = blake3::Hasher::new();
    h.update(&g1_bytes(shared));
    h.update(&(uid as u32).to_be_bytes());
    let mask = h.finalize();
    let mut dek = [0u8; 32];
    for k in 0..32 {
        dek[k] = ct.slots[uid - 1][k] ^ mask.as_bytes()[k];
    }
    sym_dec(&dek, b"PLBE-TT", &ct.ct, &ct.tag)
}

fn tt_trace_keys(pk: &[G1Projective], pirates: &[(usize, Fr)]) -> Option<usize> {
    if pirates.is_empty() {
        return None;
    }
    let probe = b"plbe-trace-probe";
    let decodes = |cutoff: usize| -> bool {
        let ct = tt_encrypt_index(pk, probe, cutoff);
        pirates
            .iter()
            .any(|&(u, s)| tt_decrypt(u, s, &ct).as_deref() == Some(probe.as_slice()))
    };
    if !decodes(1) {
        return None;
    }
    let (mut lo, mut hi) = (1usize, pk.len() + 1);
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if decodes(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

// --- 2. NNL01 Complete Subtree Broadcast Encryption ---
fn cs_cover(cap: usize, auth: &HashSet<usize>) -> Vec<usize> {
    fn dfs(node: usize, lo: usize, hi: usize, auth: &HashSet<usize>, out: &mut Vec<usize>) {
        if (lo..=hi).all(|u| auth.contains(&u)) {
            out.push(node);
            return;
        }
        if lo == hi {
            return;
        }
        let mid = (lo + hi) / 2;
        if (lo..=mid).any(|u| auth.contains(&u)) {
            dfs(node * 2, lo, mid, auth, out);
        }
        if ((mid + 1)..=hi).any(|u| auth.contains(&u)) {
            dfs(node * 2 + 1, mid + 1, hi, auth, out);
        }
    }
    let mut out = Vec::new();
    dfs(1, 1, cap, auth, &mut out);
    out
}

// --- 3. ABDP15 IPFE ---
fn ipfe_decrypt(y_vec: &[i64], sk_y: Fr, ct0: G1Projective, cts: &[G1Projective], bound: i64) -> i64 {
    let g = G1Projective::generator();
    let mut prod = G1Projective::zero();
    for (&c_i, &y_i) in cts.iter().zip(y_vec.iter()) {
        if y_i >= 0 {
            prod += c_i * Fr::from(y_i as u64);
        } else {
            prod -= c_i * Fr::from((-y_i) as u64);
        }
    }
    let target = prod - ct0 * sk_y;
    let m = ((bound as f64).sqrt() as i64) + 1;
    let mut table: HashMap<Vec<u8>, i64> = HashMap::with_capacity(m as usize);
    let mut cur = G1Projective::zero();
    for j in 0..m {
        table.insert(g1_bytes(cur), j);
        cur += g;
    }
    let step = g * Fr::from(m as u64);
    let mut gamma = target;
    for i in 0..=m {
        if let Some(&j) = table.get(&g1_bytes(gamma)) {
            return i * m + j;
        }
        gamma -= step;
    }
    let mut gamma_neg = -target;
    for i in 0..=m {
        if let Some(&j) = table.get(&g1_bytes(gamma_neg)) {
            return -(i * m + j);
        }
        gamma_neg -= step;
    }
    panic!("IPFE discrete log out of BSGS bound");
}

fn main() {
    let n: usize = env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(8);
    let mut rng = rand::thread_rng();
    let g = G1Projective::generator();

    // 1) PLBE Traitor Tracing
    let msk_tt: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
    let pk_tt: Vec<G1Projective> = msk_tt.iter().map(|&s| g * s).collect();
    let ct_all = tt_encrypt_index(&pk_tt, b"b08:vip-broadcast-key", 1);
    assert_eq!(tt_decrypt(1, msk_tt[0], &ct_all).as_deref(), Some(b"b08:vip-broadcast-key".as_slice()));
    assert_eq!(tt_decrypt(n, msk_tt[n - 1], &ct_all).as_deref(), Some(b"b08:vip-broadcast-key".as_slice()));

    let cutoff = (n / 2) + 1;
    let ct_cut = tt_encrypt_index(&pk_tt, b"b08:trace-probe", cutoff);
    assert!(tt_decrypt(1, msk_tt[0], &ct_cut).is_none());
    assert!(tt_decrypt(cutoff - 1, msk_tt[cutoff - 2], &ct_cut).is_none());
    assert_eq!(tt_decrypt(cutoff, msk_tt[cutoff - 1], &ct_cut).as_deref(), Some(b"b08:trace-probe".as_slice()));
    assert_eq!(tt_decrypt(n, msk_tt[n - 1], &ct_cut).as_deref(), Some(b"b08:trace-probe".as_slice()));

    let (pirate_a, pirate_b) = (3usize, n - 1);
    let caught = tt_trace_keys(&pk_tt, &[(pirate_a, msk_tt[pirate_a - 1]), (pirate_b, msk_tt[pirate_b - 1])]);
    assert!(caught == Some(pirate_a) || caught == Some(pirate_b));

    // 2) NNL01 Broadcast Encryption
    let cap = n.next_power_of_two();
    let mut node_keys = vec![[0u8; 32]; 2 * cap];
    for nk in node_keys.iter_mut().skip(1) {
        rng.fill_bytes(nk);
    }
    let (rev1, rev2) = (2usize, n - 1);
    let auth_vec: Vec<usize> = (1..=n).filter(|&u| u != rev1 && u != rev2).collect();
    let auth_set: HashSet<usize> = auth_vec.iter().copied().collect();
    let aad = format!("NNL01:{:?}", auth_vec);
    let cover = cs_cover(cap, &auth_set);
    let mut dek = [0u8; 32];
    rng.fill_bytes(&mut dek);
    let mut wrapped: HashMap<usize, (Vec<u8>, [u8; 32])> = HashMap::new();
    for &node in &cover {
        let mut n_aad = aad.as_bytes().to_vec();
        n_aad.extend_from_slice(&(node as u32).to_be_bytes());
        wrapped.insert(node, sym_enc(&node_keys[node], &n_aad, &dek));
    }
    let (bc_ct, bc_tag) = sym_enc(&dek, aad.as_bytes(), b"b08:classified-stream");

    let bc_dec = |uid: usize| -> Option<Vec<u8>> {
        let mut cur = cap + (uid - 1);
        while cur >= 1 {
            if let Some((w_ct, w_tag)) = wrapped.get(&cur) {
                let mut n_aad = aad.as_bytes().to_vec();
                n_aad.extend_from_slice(&(cur as u32).to_be_bytes());
                if let Some(d_bytes) = sym_dec(&node_keys[cur], &n_aad, w_ct, w_tag) {
                    let d_arr: [u8; 32] = d_bytes.try_into().unwrap();
                    return sym_dec(&d_arr, aad.as_bytes(), &bc_ct, &bc_tag);
                }
            }
            cur /= 2;
        }
        None
    };
    assert_eq!(bc_dec(1).as_deref(), Some(b"b08:classified-stream".as_slice()));
    assert_eq!(bc_dec(n).as_deref(), Some(b"b08:classified-stream".as_slice()));
    assert!(bc_dec(rev1).is_none());
    assert!(bc_dec(rev2).is_none());

    // 3) ABDP15 IPFE (dim = N)
    let msk_ip: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
    let pk_ip: Vec<G1Projective> = msk_ip.iter().map(|&s| g * s).collect();
    let vec_x: Vec<i64> = (0..n).map(|i| ((i % 5) + 1) as i64).collect();
    let vec_y: Vec<i64> = (0..n).map(|i| ((i % 3) as i64) - 1).collect();
    let expected_ip: i64 = vec_x.iter().zip(vec_y.iter()).map(|(x, y)| x * y).sum();

    let r_ip = Fr::rand(&mut rng);
    let ct0 = g * r_ip;
    let cts: Vec<G1Projective> = pk_ip
        .iter()
        .zip(vec_x.iter())
        .map(|(&h, &x)| h * r_ip + g * Fr::from(x as u64))
        .collect();
    let mut sk_y = Fr::zero();
    for (&s, &y) in msk_ip.iter().zip(vec_y.iter()) {
        if y >= 0 {
            sk_y += s * Fr::from(y as u64);
        } else {
            sk_y -= s * Fr::from((-y) as u64);
        }
    }
    let ip_res = ipfe_decrypt(&vec_y, sk_y, ct0, &cts, 10000);
    assert_eq!(ip_res, expected_ip);
}

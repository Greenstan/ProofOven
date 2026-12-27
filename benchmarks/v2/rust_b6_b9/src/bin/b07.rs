//! Benchmark v2 B7: Native Rust BLS12-381 Type-3 Pairings + RFC 9591 FROST (t, N).
//! Uses ark-bls12-381, ark-ec, ark-ff, sha2, rand.

use ark_bls12_381::{Bls12_381, Fr, G1Affine, G1Projective, G2Affine, G2Projective};
use ark_ec::pairing::Pairing;
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup};
use ark_ff::{BigInteger, Field, PrimeField, UniformRand, Zero};
use sha2::{Digest, Sha256};
use std::env;

fn hash_to_fr(tag: &[u8], parts: &[&[u8]]) -> Fr {
    let mut h = Sha256::new();
    h.update(tag);
    for p in parts {
        h.update((p.len() as u32).to_be_bytes());
        h.update(p);
    }
    Fr::from_le_bytes_mod_order(&h.finalize())
}

fn hash_to_g1(msg: &[u8]) -> G1Projective {
    let s = hash_to_fr(b"BLS12_381::H2G1::", &[msg]);
    G1Projective::generator() * s
}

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

fn lagrange_coeff(id: u64, ids: &[u64]) -> Fr {
    let xi = Fr::from(id);
    let mut num = Fr::from(1u64);
    let mut den = Fr::from(1u64);
    for &j in ids {
        if j != id {
            let xj = Fr::from(j);
            num *= -xj;
            den *= xi - xj;
        }
    }
    num * den.inverse().unwrap()
}

fn main() {
    let n: usize = env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(5);
    let t: usize = (n + 1) / 2;
    let msg = b"b07:bls12-381-and-frost-quorum";

    // 1) BLS12-381 Type-3 Pairing Bilinearity + N-Signer Aggregate Signature
    let g1 = G1Projective::generator();
    let g2 = G2Projective::generator();
    let a_s = Fr::from(71023u64);
    let b_s = Fr::from(91847u64);
    let e_ab = Bls12_381::pairing(g1 * a_s, g2 * b_s);
    let e_base = Bls12_381::pairing(g1, g2) * (a_s * b_s);
    assert_eq!(e_ab, e_base);

    let h_m = hash_to_g1(msg);
    let mut agg_pk = G2Projective::zero();
    let mut agg_sig = G1Projective::zero();
    for i in 0..n {
        let sk_i = Fr::from(100003u64 + (i as u64) * 7919u64);
        let pk_i = g2 * sk_i;
        let sig_i = h_m * sk_i;
        assert_eq!(
            Bls12_381::pairing(sig_i, G2Affine::generator()),
            Bls12_381::pairing(h_m, pk_i)
        );
        agg_pk += pk_i;
        agg_sig += sig_i;
    }
    assert_eq!(
        Bls12_381::pairing(agg_sig, G2Affine::generator()),
        Bls12_381::pairing(h_m, agg_pk)
    );
    let h_bad = hash_to_g1(b"b07:tampered-msg");
    assert_ne!(
        Bls12_381::pairing(agg_sig, G2Affine::generator()),
        Bls12_381::pairing(h_bad, agg_pk)
    );

    // 2) RFC 9591 FROST (t, N) Threshold Schnorr over BLS12-381 G1
    let mut rng = rand::thread_rng();
    let coeffs: Vec<Fr> = (0..t).map(|_| Fr::rand(&mut rng)).collect();
    let gpk = g1 * coeffs[0];
    let mut shares = Vec::with_capacity(n);
    for idx in 1..=(n as u64) {
        let x = Fr::from(idx);
        let mut x_pow = Fr::from(1u64);
        let mut val = Fr::zero();
        for &c in &coeffs {
            val += c * x_pow;
            x_pow *= x;
        }
        shares.push((idx, val));
    }

    let mut nonces = Vec::with_capacity(t);
    let mut comms = Vec::with_capacity(t);
    let mut b_enc = Vec::new();
    for i in 0..t {
        let uid = shares[i].0;
        let d = Fr::rand(&mut rng);
        let e = Fr::rand(&mut rng);
        let d_pt = g1 * d;
        let e_pt = g1 * e;
        b_enc.extend_from_slice(&uid.to_be_bytes());
        b_enc.extend_from_slice(&g1_bytes(d_pt));
        b_enc.extend_from_slice(&g1_bytes(e_pt));
        nonces.push((uid, d, e));
        comms.push((uid, d_pt, e_pt));
    }

    let rhos: Vec<Fr> = comms
        .iter()
        .map(|(uid, _, _)| hash_to_fr(b"FROST-rho", &[&uid.to_be_bytes(), msg, &b_enc]))
        .collect();
    let mut r_grp = G1Projective::zero();
    for (i, (_, d_pt, e_pt)) in comms.iter().enumerate() {
        r_grp += *d_pt + (*e_pt * rhos[i]);
    }
    let chal = hash_to_fr(b"FROST-chal", &[&g1_bytes(r_grp), &g1_bytes(gpk), msg]);
    let ids: Vec<u64> = comms.iter().map(|(u, _, _)| *u).collect();

    let mut z_agg = Fr::zero();
    for i in 0..t {
        let (uid, s_i) = shares[i];
        let (_, d_i, e_i) = nonces[i];
        let lam_i = lagrange_coeff(uid, &ids);
        let z_i = d_i + e_i * rhos[i] + lam_i * s_i * chal;
        z_agg += z_i;
    }

    // Verify FROST signature and forgery rejection
    let verify = |m: &[u8]| -> bool {
        let c = hash_to_fr(b"FROST-chal", &[&g1_bytes(r_grp), &g1_bytes(gpk), m]);
        (g1 * z_agg).into_affine() == (r_grp + gpk * c).into_affine()
    };
    assert!(verify(msg));
    assert!(!verify(b"b07:forged-frost"));
    let _ = G1Affine::identity();
}

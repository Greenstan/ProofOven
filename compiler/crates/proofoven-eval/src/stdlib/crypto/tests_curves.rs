#![cfg(test)]

use crate::stdlib::math::mod_norm;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use super::ct_limbs::{ct_eq_bytes, ct_eq_u64, ct_select_u64, ct_select_u8, u64x4_lt_ct};
use super::curve_params::{ed25519_params, p256_order, ristretto_order};
use super::ec_ops::{curve_generator, curve_identity, ec_add, ec_is_on_curve, ec_neg, ec_points_equal, ec_scalar_mul};
use super::ec_point::make_ristretto_point;
use super::ed25519::{EdExt, ed_mul_base};
use super::fp25519::{ED25519_L, Fp25519};
use super::mlkem_ntt::{MLKEM_Q, mlkem_compress};
use super::p256_curve::{P256Proj, p256_mul_base};
use super::p256_field::{Fp256, P256_N, P256_P};
use super::symmetric::{GhashTable, chacha20_poly1305_tag};
use super::tests::{ed25519_check_eq_bigint, next_u64, p256_check_eq_bigint, rand_bigint_256};

#[test]
fn test_p256_curve_identities() {
    let g = curve_generator("P256");
    let o = curve_identity("P256");
    let n = p256_order();

    p256_check_eq_bigint(&g);
    let g2 = ec_scalar_mul(&g, &BigInt::from(2)).unwrap();
    let g2_add = ec_add(&g, &g).unwrap();
    assert!(ec_points_equal(&g2, &g2_add));
    p256_check_eq_bigint(&g2);

    let g3 = ec_scalar_mul(&g, &BigInt::from(3)).unwrap();
    let g3_add = ec_add(&g2, &g).unwrap();
    assert!(ec_points_equal(&g3, &g3_add));
    p256_check_eq_bigint(&g3);

    let g_big = ec_scalar_mul(&g, &BigInt::from(1_234_567)).unwrap();
    p256_check_eq_bigint(&g_big);

    // Order & identity laws
    assert!(ec_points_equal(&ec_scalar_mul(&g, &BigInt::zero()).unwrap(), &o));
    assert!(ec_points_equal(&ec_scalar_mul(&g, &BigInt::one()).unwrap(), &g));
    assert!(ec_points_equal(&ec_scalar_mul(&g, &n).unwrap(), &o));
    let n_minus_1_g = ec_scalar_mul(&g, &(&n - BigInt::one())).unwrap();
    p256_check_eq_bigint(&n_minus_1_g);
    assert!(ec_points_equal(&ec_add(&n_minus_1_g, &g).unwrap(), &o));
    assert!(ec_points_equal(&ec_neg(&g).unwrap(), &n_minus_1_g));
    assert!(ec_points_equal(&ec_add(&ec_neg(&g_big).unwrap(), &g_big).unwrap(), &o));
    assert!(ec_points_equal(&ec_add(&o, &g).unwrap(), &g));
    assert!(ec_points_equal(&ec_add(&g, &o).unwrap(), &g));
    assert!(ec_points_equal(&ec_scalar_mul(&o, &BigInt::from(42)).unwrap(), &o));

    // Negative scalars
    let neg5 = ec_scalar_mul(&g, &BigInt::from(-5)).unwrap();
    let pos5 = ec_scalar_mul(&g, &BigInt::from(5)).unwrap();
    assert!(ec_points_equal(&ec_add(&neg5, &pos5).unwrap(), &o));

    // Homomorphism a*G + b*G == (a+b)*G for 256-bit random scalars
    let mut rng = 0xdead_beef_cafe_babeu64;
    for _ in 0..8 {
        let a = rand_bigint_256(&mut rng);
        let b = rand_bigint_256(&mut rng);
        let pa = ec_scalar_mul(&g, &a).unwrap();
        let pb = ec_scalar_mul(&g, &b).unwrap();
        let p_sum = ec_add(&pa, &pb).unwrap();
        let p_ab = ec_scalar_mul(&g, &(&a + &b)).unwrap();
        p256_check_eq_bigint(&p_ab);
        assert!(ec_points_equal(&p_sum, &p_ab));
    }
}

#[test]
fn test_ristretto255_curve_identities_and_schnorr() {
    let b = curve_generator("Ristretto255");
    let o = curve_identity("Ristretto255");
    let l = ristretto_order();

    ed25519_check_eq_bigint(&b);
    let b2 = ec_scalar_mul(&b, &BigInt::from(2)).unwrap();
    let b2_add = ec_add(&b, &b).unwrap();
    assert!(ec_points_equal(&b2, &b2_add));
    ed25519_check_eq_bigint(&b2);

    // Verify dedicated EdExt::double matches complete EdExt::add(P, P)
    let params = ed25519_params();
    let b_ext = EdExt::from_affine(
        Fp25519::from_bigint(&params.bx),
        Fp25519::from_bigint(&params.by),
    );
    let (dx, dy) = b_ext.double().to_affine();
    let (ax, ay) = b_ext.add(b_ext).to_affine();
    assert_eq!(dx, ax);
    assert_eq!(dy, ay);

    let b3 = ec_scalar_mul(&b, &BigInt::from(3)).unwrap();
    let b3_add = ec_add(&b2, &b).unwrap();
    assert!(ec_points_equal(&b3, &b3_add));
    ed25519_check_eq_bigint(&b3);

    let b_hex = ec_scalar_mul(&b, &BigInt::from(0x123456)).unwrap();
    ed25519_check_eq_bigint(&b_hex);

    // Order & identity laws
    assert!(ec_points_equal(&ec_scalar_mul(&b, &BigInt::zero()).unwrap(), &o));
    assert!(ec_points_equal(&ec_scalar_mul(&b, &BigInt::one()).unwrap(), &b));
    assert!(ec_points_equal(&ec_scalar_mul(&b, &l).unwrap(), &o));
    let l_minus_1_b = ec_scalar_mul(&b, &(&l - BigInt::one())).unwrap();
    ed25519_check_eq_bigint(&l_minus_1_b);
    assert!(ec_points_equal(&ec_add(&l_minus_1_b, &b).unwrap(), &o));
    assert!(ec_points_equal(&ec_neg(&b).unwrap(), &l_minus_1_b));
    assert!(ec_points_equal(&ec_add(&ec_neg(&b_hex).unwrap(), &b_hex).unwrap(), &o));

    // Negative scalars
    let neg5 = ec_scalar_mul(&b, &BigInt::from(-5)).unwrap();
    let pos5 = ec_scalar_mul(&b, &BigInt::from(5)).unwrap();
    assert!(ec_points_equal(&ec_add(&neg5, &pos5).unwrap(), &o));

    // Homomorphism a*B + b*B == (a+b)*B & Schnorr verification g^(r + c*sk) == g^r + (g^sk)^c
    let mut rng = 0x1122_3344_5566_7788u64;
    for _ in 0..8 {
        let sk = rand_bigint_256(&mut rng);
        let r = rand_bigint_256(&mut rng);
        let c = rand_bigint_256(&mut rng);

        let pk = ec_scalar_mul(&b, &sk).unwrap();
        let commit = ec_scalar_mul(&b, &r).unwrap();
        let z = mod_norm(&(&r + &c * &sk), &l);
        let lhs = ec_scalar_mul(&b, &z).unwrap();
        let rhs = ec_add(&commit, &ec_scalar_mul(&pk, &c).unwrap()).unwrap();
        ed25519_check_eq_bigint(&lhs);
        assert!(ec_points_equal(&lhs, &rhs), "Schnorr equation failed");
    }
}

#[test]
fn test_ristretto255_rejects_small_subgroup_torsion_points() {
    let params = ed25519_params();
    let b = curve_generator("Ristretto255");
    let o = curve_identity("Ristretto255");
    let b_12345 = ec_scalar_mul(&b, &BigInt::from(12345)).unwrap();

    // Prime-order-l subgroup elements must be accepted.
    assert_eq!(ec_is_on_curve(&o).unwrap(), true);
    assert_eq!(ec_is_on_curve(&b).unwrap(), true);
    assert_eq!(ec_is_on_curve(&b_12345).unwrap(), true);

    // Exact Ed25519 order-2 torsion point (0, p - 1): satisfies -x^2 + y^2 == 1 + d*x^2*y^2
    // on the full curve, but is NOT in the prime-order-l subgroup.
    let torsion_order2 = make_ristretto_point(BigInt::zero(), &params.p - BigInt::one());
    let x = Fp25519::ZERO;
    let y = Fp25519::from_bigint(&(&params.p - BigInt::one()));
    assert_eq!(
        y.sqr().sub(x.sqr()),
        Fp25519::ONE.add(Fp25519::D.mul(x.sqr()).mul(y.sqr())),
        "order-2 torsion point must satisfy full curve equation"
    );
    assert_eq!(
        ec_is_on_curve(&torsion_order2).unwrap(),
        false,
        "order-2 torsion point (0, p - 1) must be rejected by Ristretto255 prime-order subgroup check"
    );

    // Mixed-order point B + (0, p - 1) of order 2*l must also be rejected.
    let mixed_order = ec_add(&b, &torsion_order2).unwrap();
    assert_eq!(
        ec_is_on_curve(&mixed_order).unwrap(),
        false,
        "mixed-order point B + T2 must be rejected by prime-order subgroup check"
    );
}

#[test]
fn test_ct_primitives_and_complete_p256_ed25519_edge_cases() {
    // 1. Constant-time primitives
    assert_eq!(ct_eq_u64(0, 0), u64::MAX);
    assert_eq!(ct_eq_u64(42, 42), u64::MAX);
    assert_eq!(ct_eq_u64(u64::MAX, u64::MAX), u64::MAX);
    assert_eq!(ct_eq_u64(0, 1), 0);
    assert_eq!(ct_eq_u64(1, 0), 0);
    assert_eq!(ct_eq_u64(0, 1u64 << 63), 0);
    assert_eq!(ct_eq_u64(u64::MAX, u64::MAX - 1), 0);
    assert_eq!(ct_select_u64(u64::MAX, 0xaaaa, 0xbbbb), 0xaaaa);
    assert_eq!(ct_select_u64(0, 0xaaaa, 0xbbbb), 0xbbbb);
    assert_eq!(ct_eq_bytes(b"hello", b"hello"), 0xFF);
    assert_eq!(ct_eq_bytes(b"hello", b"hellx"), 0x00);
    assert_eq!(ct_eq_bytes(b"hello", b"hell"), 0x00);
    assert_eq!(ct_select_u8(0xFF, 0x12, 0x34), 0x12);
    assert_eq!(ct_select_u8(0x00, 0x12, 0x34), 0x34);

    assert!(u64x4_lt_ct(&[0, 0, 0, 0], &[1, 0, 0, 0]));
    assert!(!u64x4_lt_ct(&[1, 0, 0, 0], &[1, 0, 0, 0]));
    assert!(!u64x4_lt_ct(&[2, 0, 0, 0], &[1, 0, 0, 0]));
    assert!(u64x4_lt_ct(&[u64::MAX, 0, 0, 0], &[0, 1, 0, 0]));
    assert!(!u64x4_lt_ct(&[0, 1, 0, 0], &[u64::MAX, 0, 0, 0]));
    assert!(u64x4_lt_ct(&[0, 0, 0, 0], &P256_P));
    assert!(!u64x4_lt_ct(&P256_P, &P256_P));

    // 2. Complete branchless P-256 projective addition edge cases
    let g = P256Proj::from_affine(Fp256::GX, Fp256::GY);
    let neg_g = P256Proj::from_affine(Fp256::GX, Fp256::GY.neg());
    let o = P256Proj::INF;

    // P + P == 2P (both via complete add and via dedicated complete double)
    assert_eq!(g.add(g).to_affine(), g.double().to_affine());
    let p7 = g.mul_scalar(&[7, 0, 0, 0]);
    assert_eq!(p7.add(p7).to_affine(), p7.double().to_affine());
    assert_eq!(p7.add(p7).to_affine(), g.mul_scalar(&[14, 0, 0, 0]).to_affine());

    // P + (-P) == O (with nonzero Y so subsequent ops on result remain valid!)
    let sum_inv = g.add(neg_g);
    assert_eq!(sum_inv.to_affine(), None);
    assert_eq!(sum_inv.add(g).to_affine(), g.to_affine());
    assert_eq!(g.add(sum_inv).to_affine(), g.to_affine());
    assert_eq!(sum_inv.double().to_affine(), None);
    assert_eq!(sum_inv.add(sum_inv).to_affine(), None);

    // O + P == P, P + O == P, O + O == O, 2*O == O
    assert_eq!(o.add(g).to_affine(), g.to_affine());
    assert_eq!(g.add(o).to_affine(), g.to_affine());
    assert_eq!(o.add(o).to_affine(), None);
    assert_eq!(o.double().to_affine(), None);

    // 0 * G == O, n * G == O, k * O == O
    assert_eq!(g.mul_scalar(&[0, 0, 0, 0]).to_affine(), None);
    assert_eq!(p256_mul_base(&[0, 0, 0, 0]).to_affine(), None);
    assert_eq!(g.mul_scalar(&P256_N).to_affine(), None);
    assert_eq!(p256_mul_base(&P256_N).to_affine(), None);
    assert_eq!(o.mul_scalar(&[12345, 0, 0, 0]).to_affine(), None);

    // 3. Constant-time Ed25519 edge cases
    let b = EdExt::from_affine(Fp25519::BX, Fp25519::BY);
    let neg_b = EdExt::from_affine(Fp25519::BX.neg(), Fp25519::BY);
    let id = EdExt::ID;

    assert_eq!(b.add(b).to_affine(), b.double().to_affine());
    assert_eq!(b.add(neg_b).to_affine(), id.to_affine());
    assert_eq!(id.add(b).to_affine(), b.to_affine());
    assert_eq!(b.add(id).to_affine(), b.to_affine());
    assert_eq!(id.add(id).to_affine(), id.to_affine());
    assert_eq!(b.mul_scalar(&[0, 0, 0, 0]).to_affine(), id.to_affine());
    assert_eq!(ed_mul_base(&[0, 0, 0, 0]).to_affine(), id.to_affine());
    assert_eq!(b.mul_scalar(&ED25519_L).to_affine(), id.to_affine());
    assert_eq!(ed_mul_base(&ED25519_L).to_affine(), id.to_affine());
    assert_eq!(id.mul_scalar(&[98765, 0, 0, 0]).to_affine(), id.to_affine());

    // 4. Exhaustive check of branchless Barrett ML-KEM compression vs exact integer division
    for d in [1usize, 4, 5, 10, 11] {
        let mask = (1u32 << d) - 1;
        for x in 0u16..(MLKEM_Q as u16) {
            let expected = (((((x as u32) << d) + 1664) / MLKEM_Q) & mask) as u16;
            assert_eq!(mlkem_compress(x, d), expected, "compress mismatch at x={x}, d={d}");
        }
    }
}

#[test]
fn test_shoup_ghash_and_donna64_poly1305_match_reference() {
    // Reference bit-by-bit NIST SP 800-38D Algorithm 1 GHASH multiply
    fn ghash_mul_ref(x: u128, y: u128) -> u128 {
        const R: u128 = 0xe100_0000_0000_0000_0000_0000_0000_0000u128;
        let mut z = 0u128;
        let mut v = y;
        for i in 0..128 {
            if ((x >> (127 - i)) & 1) == 1 {
                z ^= v;
            }
            let lsb = v & 1;
            v >>= 1;
            if lsb == 1 {
                v ^= R;
            }
        }
        z
    }

    // Reference BigInt RFC 8439 Poly1305
    fn poly1305_aead_ref(otk: &[u8; 32], aad: &[u8], ct: &[u8]) -> [u8; 16] {
        let mut r_bytes = [0u8; 16];
        r_bytes.copy_from_slice(&otk[0..16]);
        r_bytes[3] &= 15;
        r_bytes[7] &= 15;
        r_bytes[11] &= 15;
        r_bytes[15] &= 15;
        r_bytes[4] &= 252;
        r_bytes[8] &= 252;
        r_bytes[12] &= 252;
        let r = BigInt::from_bytes_le(Sign::Plus, &r_bytes);
        let s = BigInt::from_bytes_le(Sign::Plus, &otk[16..32]);
        let p = (BigInt::one() << 130) - BigInt::from(5);

        let aad_pad = (16 - (aad.len() % 16)) % 16;
        let ct_pad = (16 - (ct.len() % 16)) % 16;
        let mut msg = Vec::new();
        msg.extend_from_slice(aad);
        msg.resize(msg.len() + aad_pad, 0);
        msg.extend_from_slice(ct);
        msg.resize(msg.len() + ct_pad, 0);
        msg.extend_from_slice(&(aad.len() as u64).to_le_bytes());
        msg.extend_from_slice(&(ct.len() as u64).to_le_bytes());

        let mut acc = BigInt::zero();
        for chunk in msg.chunks(16) {
            let mut buf = [0u8; 17];
            buf[..chunk.len()].copy_from_slice(chunk);
            buf[chunk.len()] = 0x01;
            let n = BigInt::from_bytes_le(Sign::Plus, &buf[..chunk.len() + 1]);
            acc = ((acc + n) * &r) % &p;
        }
        acc += s;
        let le = crate::stdlib::bigint_to_le_bytes_fixed(&acc, 16);
        le.try_into().unwrap()
    }

    let mut rng = 0xa1b2_c3d4_e5f6_7890u64;
    // Test 4-bit Shoup GHASH against reference across edge values and 64 random pairs
    let edges = [0u128, 1, 1 << 127, 1 << 126, u128::MAX, 0xe100_0000_0000_0000_0000_0000_0000_0000];
    for &h in &edges {
        let tbl = GhashTable::new(h);
        for &x in &edges {
            assert_eq!(tbl.mul(x), ghash_mul_ref(x, h));
        }
    }
    for _ in 0..64 {
        let h = ((next_u64(&mut rng) as u128) << 64) | (next_u64(&mut rng) as u128);
        let tbl = GhashTable::new(h);
        let x = ((next_u64(&mut rng) as u128) << 64) | (next_u64(&mut rng) as u128);
        assert_eq!(tbl.mul(x), ghash_mul_ref(x, h));
    }

    // Test Donna-64 Poly1305 against BigInt reference across edge lengths & 0xFF saturation
    for aad_len in [0usize, 1, 15, 16, 17, 32] {
        for ct_len in [0usize, 1, 15, 16, 17, 31, 64, 127] {
            let mut otk = [0u8; 32];
            for chunk in otk.chunks_mut(8) {
                chunk.copy_from_slice(&next_u64(&mut rng).to_le_bytes());
            }
            let mut aad = vec![0u8; aad_len];
            for b in &mut aad {
                *b = next_u64(&mut rng) as u8;
            }
            let mut ct = vec![0u8; ct_len];
            for b in &mut ct {
                *b = next_u64(&mut rng) as u8;
            }
            assert_eq!(
                chacha20_poly1305_tag(&otk, &aad, &ct),
                poly1305_aead_ref(&otk, &aad, &ct),
                "Poly1305 mismatch at aad_len={aad_len}, ct_len={ct_len}"
            );
        }
    }
    // Saturation edge case: all-0xFF otk, aad, ct
    let ff_otk = [0xffu8; 32];
    let ff_data = [0xffu8; 64];
    assert_eq!(
        chacha20_poly1305_tag(&ff_otk, &ff_data, &ff_data),
        poly1305_aead_ref(&ff_otk, &ff_data, &ff_data)
    );
}

#![cfg(test)]

use crate::stdlib::math::mod_inv_big;
use crate::stdlib::math::mod_norm;
use crate::stdlib::parse_raw_bigint;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::One;
use num_traits::Zero;
use super::ct_limbs::u64x4_to_bigint;
use super::curve_params::{ed25519_params, p256_params};
use super::ec_ops::ec_is_on_curve;
use super::ed25519::{EdExt, ed_mul_base};
use super::fp25519::{ED25519_L, ED25519_P, Fp25519};
use super::p256_curve::{P256Proj, p256_mul_base};
use super::p256_field::{Fp256, P256_N, P256_P};

pub(super) fn next_u64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

pub(super) fn rand_bigint_256(state: &mut u64) -> BigInt {
    let limbs = [
        next_u64(state),
        next_u64(state),
        next_u64(state),
        next_u64(state),
    ];
    u64x4_to_bigint(limbs)
}

pub(super) fn p256_check_eq_bigint(pt: &Value) {
    let Value::Map(m) = pt else {
        panic!("not an EC point");
    };
    if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
        return;
    }
    let params = p256_params();
    let b = parse_raw_bigint("0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b")
        .unwrap();
    let x = value_to_bigint(m.get("x").unwrap()).unwrap();
    let y = value_to_bigint(m.get("y").unwrap()).unwrap();
    assert!(x >= BigInt::zero() && x < params.p);
    assert!(y >= BigInt::zero() && y < params.p);
    let lhs = mod_norm(&(&y * &y), &params.p);
    let rhs = mod_norm(&(&x * &x * &x - BigInt::from(3) * &x + &b), &params.p);
    assert_eq!(lhs, rhs, "P256 point failed BigInt curve equation");
    assert!(ec_is_on_curve(pt).unwrap());
}

pub(super) fn ed25519_check_eq_bigint(pt: &Value) {
    let Value::Map(m) = pt else {
        panic!("not an EC point");
    };
    let params = ed25519_params();
    let d = mod_norm(
        &(BigInt::from(-121665) * mod_inv_big(&BigInt::from(121666), &params.p).unwrap()),
        &params.p,
    );
    let x = value_to_bigint(m.get("x").unwrap()).unwrap();
    let y = value_to_bigint(m.get("y").unwrap()).unwrap();
    assert!(x >= BigInt::zero() && x < params.p);
    assert!(y >= BigInt::zero() && y < params.p);
    let x2 = mod_norm(&(&x * &x), &params.p);
    let y2 = mod_norm(&(&y * &y), &params.p);
    let lhs = mod_norm(&(&y2 - &x2), &params.p);
    let rhs = mod_norm(&(BigInt::one() + &d * &x2 * &y2), &params.p);
    assert_eq!(lhs, rhs, "Ed25519 point failed BigInt curve equation");
    assert!(ec_is_on_curve(pt).unwrap());
}

#[test]
fn test_constants_match_bigint() {
    let p256 = p256_params();
    assert_eq!(u64x4_to_bigint(P256_P), p256.p);
    assert_eq!(u64x4_to_bigint(P256_N), p256.n);
    let b = parse_raw_bigint("0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b")
        .unwrap();
    assert_eq!(Fp256::B.to_bigint(), b);
    assert_eq!(Fp256::GX.to_bigint(), p256.gx);
    assert_eq!(Fp256::GY.to_bigint(), p256.gy);
    assert_eq!(Fp256::ONE.to_bigint(), BigInt::one());
    assert_eq!(Fp256::ZERO.to_bigint(), BigInt::zero());

    let ed = ed25519_params();
    assert_eq!(u64x4_to_bigint(ED25519_P), ed.p);
    assert_eq!(u64x4_to_bigint(ED25519_L), ed.l);
    assert_eq!(Fp25519::BX.to_bigint(), ed.bx);
    assert_eq!(Fp25519::BY.to_bigint(), ed.by);
    let d = mod_norm(
        &(BigInt::from(-121665) * mod_inv_big(&BigInt::from(121666), &ed.p).unwrap()),
        &ed.p,
    );
    let two_d = mod_norm(&(BigInt::from(2) * &d), &ed.p);
    assert_eq!(Fp25519::D.to_bigint(), d);
    assert_eq!(Fp25519::TWO_D.to_bigint(), two_d);
    assert_eq!(Fp25519::ONE.to_bigint(), BigInt::one());
    assert_eq!(Fp25519::ZERO.to_bigint(), BigInt::zero());
}

#[test]
fn test_fixed_base_tables_match_windowed_mul() {
    let mut rng = 0xfeed_face_dead_c0deu64;
    let p256_g = P256Proj::from_affine(Fp256::GX, Fp256::GY);
    let ed_b = EdExt::from_affine(Fp25519::BX, Fp25519::BY);

    let edge_scalars = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [2, 0, 0, 0],
        [15, 0, 0, 0],
        [16, 0, 0, 0],
        [0x123456, 0, 0, 0],
        [P256_N[0] - 1, P256_N[1], P256_N[2], P256_N[3]],
        [ED25519_L[0] - 1, ED25519_L[1], ED25519_L[2], ED25519_L[3]],
    ];

    for k in edge_scalars {
        assert_eq!(p256_mul_base(&k).to_affine(), p256_g.mul_scalar(&k).to_affine());
        assert_eq!(ed_mul_base(&k).to_affine(), ed_b.mul_scalar(&k).to_affine());
    }
    for _ in 0..16 {
        let k = [
            next_u64(&mut rng),
            next_u64(&mut rng),
            next_u64(&mut rng),
            next_u64(&mut rng) & 0x0fff_ffff_ffff_ffff,
        ];
        assert_eq!(p256_mul_base(&k).to_affine(), p256_g.mul_scalar(&k).to_affine());
        assert_eq!(ed_mul_base(&k).to_affine(), ed_b.mul_scalar(&k).to_affine());
    }
}

#[test]
fn test_fp256_arithmetic_against_bigint() {
    let p = &p256_params().p;
    let mut rng = 0x1234_5678_9abc_def0u64;
    let mut vals = vec![
        BigInt::zero(),
        BigInt::one(),
        BigInt::from(2),
        p - BigInt::one(),
        p - BigInt::from(2),
        p - BigInt::from(3),
        BigInt::from(u64::MAX),
        (BigInt::one() << 128) - BigInt::one(),
        (BigInt::one() << 192) - BigInt::one(),
        BigInt::from(-1),
        BigInt::from(-123456789i64),
        p + BigInt::from(42),
    ];
    for _ in 0..48 {
        vals.push(rand_bigint_256(&mut rng));
    }

    for a_raw in &vals {
        let a_big = mod_norm(a_raw, p);
        let a = Fp256::from_bigint(a_raw);
        assert_eq!(a.to_bigint(), a_big);
        assert_eq!(a.neg().to_bigint(), mod_norm(&(-&a_big), p));
        assert_eq!(a.double().to_bigint(), mod_norm(&(BigInt::from(2) * &a_big), p));
        assert_eq!(a.sqr().to_bigint(), mod_norm(&(&a_big * &a_big), p));

        if !a_big.is_zero() {
            let inv_fp = a.inv();
            let inv_big = mod_inv_big(&a_big, p).unwrap();
            assert_eq!(inv_fp.to_bigint(), inv_big);
            assert_eq!(a.mul(inv_fp), Fp256::ONE);
        } else {
            assert_eq!(a.inv(), Fp256::ZERO);
        }
    }

    for i in 0..vals.len() {
        let a_big = mod_norm(&vals[i], p);
        let b_big = mod_norm(&vals[(i * 7 + 3) % vals.len()], p);
        let a = Fp256::from_bigint(&vals[i]);
        let b = Fp256::from_bigint(&vals[(i * 7 + 3) % vals.len()]);
        assert_eq!(a.add(b).to_bigint(), mod_norm(&(&a_big + &b_big), p));
        assert_eq!(a.sub(b).to_bigint(), mod_norm(&(&a_big - &b_big), p));
        assert_eq!(a.mul(b).to_bigint(), mod_norm(&(&a_big * &b_big), p));
    }
}

#[test]
fn test_fp25519_arithmetic_against_bigint() {
    let p = &ed25519_params().p;
    let mut rng = 0xfedc_ba98_7654_3210u64;
    let mut vals = vec![
        BigInt::zero(),
        BigInt::one(),
        BigInt::from(2),
        BigInt::from(19),
        p - BigInt::one(),
        p - BigInt::from(2),
        p - BigInt::from(19),
        (BigInt::one() << 51) - BigInt::one(),
        BigInt::one() << 51,
        (BigInt::one() << 255) - BigInt::from(20),
        BigInt::from(-1),
        BigInt::from(-987654321i64),
        p + BigInt::from(100),
    ];
    for _ in 0..48 {
        vals.push(rand_bigint_256(&mut rng));
    }

    for a_raw in &vals {
        let a_big = mod_norm(a_raw, p);
        let a = Fp25519::from_bigint(a_raw);
        assert_eq!(a.to_bigint(), a_big);
        assert_eq!(a.neg().to_bigint(), mod_norm(&(-&a_big), p));
        assert_eq!(a.double().to_bigint(), mod_norm(&(BigInt::from(2) * &a_big), p));
        assert_eq!(a.sqr().to_bigint(), mod_norm(&(&a_big * &a_big), p));

        if !a_big.is_zero() {
            let inv_fp = a.inv();
            let inv_big = mod_inv_big(&a_big, p).unwrap();
            assert_eq!(inv_fp.to_bigint(), inv_big);
            assert_eq!(a.mul(inv_fp), Fp25519::ONE);
        } else {
            assert_eq!(a.inv(), Fp25519::ZERO);
        }
    }

    for i in 0..vals.len() {
        let a_big = mod_norm(&vals[i], p);
        let b_big = mod_norm(&vals[(i * 11 + 5) % vals.len()], p);
        let a = Fp25519::from_bigint(&vals[i]);
        let b = Fp25519::from_bigint(&vals[(i * 11 + 5) % vals.len()]);
        assert_eq!(a.add(b).to_bigint(), mod_norm(&(&a_big + &b_big), p));
        assert_eq!(a.sub(b).to_bigint(), mod_norm(&(&a_big - &b_big), p));
        assert_eq!(a.mul(b).to_bigint(), mod_norm(&(&a_big * &b_big), p));
    }
}


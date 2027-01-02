use ark_bls12_381::Bls12_381;
use ark_bls12_381::Fq12;
use ark_bls12_381::G1Affine;
use ark_bls12_381::G2Affine;
use ark_ec::AffineRepr;
use ark_ec::pairing::Pairing;
use ark_ff::Field as ArkField;
use ark_ff::PrimeField as ArkPrimeField;
use crate::eval::EvalSession;
use crate::stdlib::bigint_to_value;
use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::stdlib::value_to_bytes_compact;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use rand::RngCore;
use super::bls12_381::{BlsG1Prepared, BlsG2Prepared, bls_g2_gen_prepared, bls_gt_generator, bls_hash_to_g1, bls_hash_to_g1_affine, bls_hash_to_g1_affine_with_dst, make_bls_g1_point, make_bls_g2_point, make_bls_gt_point, value_to_bls_fr, value_to_bls_g1_affine, value_to_bls_g2_affine, value_to_bls_gt};
use super::curve_params::{bls_order, p256_order, p384_order, p384_prime, ristretto_order};
use super::ec_ops::{curve_generator, curve_identity, ec_add, ec_curve_name, ec_is_identity, ec_is_on_curve, ec_neg, ec_order_for_curve, ec_point_to_bytes, ec_point_to_hex, ec_points_equal, ec_scalar_mul, is_curve_namespace};
use super::ec_point::{is_ec_point, p384_from_bytes};
use super::ristretto255::ristretto_decode;
use super::sigma_ipa::{sigma_prove_ipa, sigma_verify_ipa};
use super::sigma_ristretto::sigma_pedersen_commit;
use super::threshold_exp::{make_threshold_exp_instance, parse_threshold_exp_threshold};
use super::zkp::{build_zkp_proof, verify_zkp_proof_ex};
use super::zkp_sim::{extract_zkp_call, sim_prove_zkp_call};

pub(super) fn call_ec(
    name: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "P256.order" => Ok(bigint_to_value(p256_order())),
        "P256.generator" => Ok(curve_generator("P256")),
        "P256.identity" => Ok(curve_identity("P256")),
        "P256.is_on_curve" => (|| {
            if pos_args.len() != 1 {
                return Err("P256.is_on_curve expects 1 point argument".to_string());
            }
            let v = &pos_args[0];
            if ec_curve_name(v) != Some("P256") {
                return Ok(Value::Bool(false));
            }
            Ok(Value::Bool(ec_is_on_curve(v)?))
        })(),
        "P384.order" => Ok(bigint_to_value(p384_order())),
        "P384.prime" => Ok(bigint_to_value(p384_prime())),
        "P384.generator" => Ok(curve_generator("P384")),
        "P384.identity" => Ok(curve_identity("P384")),
        "P384.is_on_curve" => (|| {
            let v = pos_args
                .first()
                .ok_or("P384.is_on_curve expects a point")?;
            if ec_curve_name(v) != Some("P384") {
                return Ok(Value::Bool(false));
            }
            Ok(Value::Bool(ec_is_on_curve(v)?))
        })(),
        "P384.add" => (|| {
            if pos_args.len() != 2 {
                return Err("P384.add(P, Q) expects 2 points".to_string());
            }
            if ec_curve_name(&pos_args[0]) != Some("P384")
                || ec_curve_name(&pos_args[1]) != Some("P384")
            {
                return Err("P384.add expects two P384 points".to_string());
            }
            ec_add(&pos_args[0], &pos_args[1])
        })(),
        "P384.mul" | "P384.scalar_mul" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(k, P) expects 2 arguments"));
            }
            let (pt, scalar_val) = if is_ec_point(&pos_args[0]) && !is_ec_point(&pos_args[1]) {
                (&pos_args[0], &pos_args[1])
            } else if is_ec_point(&pos_args[1]) && !is_ec_point(&pos_args[0]) {
                (&pos_args[1], &pos_args[0])
            } else {
                return Err(format!(
                    "{name} expects one scalar and one P384 point"
                ));
            };
            if ec_curve_name(pt) != Some("P384") {
                return Err(format!("{name} expects a P384 point"));
            }
            let scalar = value_to_bigint(scalar_val)?;
            ec_scalar_mul(pt, &scalar)
        })(),
        "P384.neg" => (|| {
            let v = pos_args.first().ok_or("P384.neg(P) expects 1 point")?;
            if ec_curve_name(v) != Some("P384") {
                return Err("P384.neg expects a P384 point".to_string());
            }
            ec_neg(v)
        })(),
        "P384.to_bytes" => (|| {
            let v = pos_args.first().ok_or("P384.to_bytes(P) expects 1 point")?;
            if ec_curve_name(v) != Some("P384") {
                return Err("P384.to_bytes expects a P384 point".to_string());
            }
            Ok(Value::Bytes(ec_point_to_bytes(v)?))
        })(),
        "P384.from_bytes" => (|| {
            let v = pos_args
                .first()
                .ok_or("P384.from_bytes(bs) expects 1 bytes argument")?;
            let bs = v.as_bytes()?;
            p384_from_bytes(&bs)
        })(),
        "Ristretto255.order" => Ok(bigint_to_value(ristretto_order())),
        "Ristretto255.generator" => Ok(curve_generator("Ristretto255")),
        "Ristretto255.identity" => Ok(curve_identity("Ristretto255")),
        "Ristretto255.is_on_curve" => (|| {
            if pos_args.len() != 1 {
                return Err("Ristretto255.is_on_curve expects 1 point argument".to_string());
            }
            let v = &pos_args[0];
            if ec_curve_name(v) != Some("Ristretto255") {
                return Ok(Value::Bool(false));
            }
            Ok(Value::Bool(ec_is_on_curve(v)?))
        })(),
        "Ristretto255.to_bytes" | "Ristretto255.encode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("{name}(P) expects 1 point argument"));
            }
            let v = &pos_args[0];
            if ec_curve_name(v) != Some("Ristretto255") || !ec_is_on_curve(v)? {
                return Err(format!("{name} expects a valid Ristretto255 point"));
            }
            Ok(Value::Bytes(ec_point_to_bytes(v)?))
        })(),
        "Ristretto255.to_hex" => (|| {
            if pos_args.len() != 1 {
                return Err("Ristretto255.to_hex(P) expects 1 point argument".to_string());
            }
            let v = &pos_args[0];
            if ec_curve_name(v) != Some("Ristretto255") || !ec_is_on_curve(v)? {
                return Err("Ristretto255.to_hex expects a valid Ristretto255 point".to_string());
            }
            Ok(Value::Str(ec_point_to_hex(v)?))
        })(),
        "Ristretto255.from_bytes" | "Ristretto255.decode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("{name}(bs) expects 1 bytes argument"));
            }
            let bs = pos_args[0].as_bytes()?;
            ristretto_decode(&bs)
        })(),
        "Ristretto255.from_hex" => (|| {
            if pos_args.len() != 1 {
                return Err("Ristretto255.from_hex(hex_str) expects 1 string argument".to_string());
            }
            let hx = pos_args[0].as_str()?;
            let bs = crate::stdlib::text_bytes::hex_decode(hx)?;
            ristretto_decode(&bs)
        })(),
        "BLS12_381.order" => Ok(bigint_to_value(bls_order())),
        "BLS12_381.g1" | "BLS12_381.generator_g1" => Ok(curve_generator("BLS12_381_G1")),
        "BLS12_381.g2" | "BLS12_381.generator_g2" => Ok(curve_generator("BLS12_381_G2")),
        "BLS12_381.identity_g1" => Ok(curve_identity("BLS12_381_G1")),
        "BLS12_381.identity_g2" => Ok(curve_identity("BLS12_381_G2")),
        "BLS12_381.gt_identity" => Ok(curve_identity("BLS12_381_GT")),
        "BLS12_381.is_gt_identity" => (|| {
            let gt = value_to_bls_gt(
                pos_args
                    .first()
                    .ok_or("BLS12_381.is_gt_identity expects 1 GT element")?,
            )?;
            Ok(Value::Bool(gt.0 == Fq12::ONE))
        })(),
        "BLS12_381.is_on_curve" => (|| {
            if pos_args.len() != 1 {
                return Err("BLS12_381.is_on_curve expects 1 point argument".to_string());
            }
            let v = &pos_args[0];
            if !matches!(
                ec_curve_name(v),
                Some("BLS12_381_G1" | "BLS12_381_G2" | "BLS12_381_GT")
            ) {
                return Ok(Value::Bool(false));
            }
            Ok(Value::Bool(ec_is_on_curve(v)?))
        })(),
        "BLS12_381.scalar_mul_g1" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.scalar_mul_g1(P, s) expects 2 args".to_string());
            }
            let p = value_to_bls_g1_affine(&pos_args[0])?;
            let fr = value_to_bls_fr(&pos_args[1])?;
            Ok(make_bls_g1_point(p.mul_bigint(fr.into_bigint())))
        })(),
        "BLS12_381.scalar_mul_g2" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.scalar_mul_g2(Q, s) expects 2 args".to_string());
            }
            let q = value_to_bls_g2_affine(&pos_args[0])?;
            let fr = value_to_bls_fr(&pos_args[1])?;
            Ok(make_bls_g2_point(q.mul_bigint(fr.into_bigint())))
        })(),
        "BLS12_381.add_g1" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.add_g1(P1, P2) expects 2 args".to_string());
            }
            let p1 = value_to_bls_g1_affine(&pos_args[0])?;
            let p2 = value_to_bls_g1_affine(&pos_args[1])?;
            Ok(make_bls_g1_point(p1.into_group() + p2))
        })(),
        "BLS12_381.add_g2" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.add_g2(Q1, Q2) expects 2 args".to_string());
            }
            let q1 = value_to_bls_g2_affine(&pos_args[0])?;
            let q2 = value_to_bls_g2_affine(&pos_args[1])?;
            Ok(make_bls_g2_point(q1.into_group() + q2))
        })(),
        "BLS12_381.pair" | "BLS12_381.pairing" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.pairing(P, Q) expects 2 points".to_string());
            }
            let p = value_to_bls_g1_affine(&pos_args[0])?;
            let q = value_to_bls_g2_affine(&pos_args[1])?;
            if p == G1Affine::generator() && q == G2Affine::generator() {
                return Ok(make_bls_gt_point(bls_gt_generator()));
            }
            Ok(make_bls_gt_point(Bls12_381::pairing(p, q)))
        })(),
        "BLS12_381.gt_pow" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.gt_pow(gt, s) expects 2 args".to_string());
            }
            let gt = value_to_bls_gt(&pos_args[0])?;
            let fr = value_to_bls_fr(&pos_args[1])?;
            Ok(make_bls_gt_point(gt * fr))
        })(),
        "BLS12_381.gt_mul" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.gt_mul(gt1, gt2) expects 2 args".to_string());
            }
            let gt1 = value_to_bls_gt(&pos_args[0])?;
            let gt2 = value_to_bls_gt(&pos_args[1])?;
            Ok(make_bls_gt_point(gt1 + gt2))
        })(),
        "BLS12_381.pairing_check" => (|| {
            if pos_args.len() != 4 {
                return Err("pairing_check(P1, Q1, P2, Q2) expects 4 points".to_string());
            }
            let p1 = value_to_bls_g1_affine(&pos_args[0])?;
            let q1 = value_to_bls_g2_affine(&pos_args[1])?;
            let p2 = value_to_bls_g1_affine(&pos_args[2])?;
            let q2 = value_to_bls_g2_affine(&pos_args[3])?;
            let prod = Bls12_381::multi_pairing([p1, -p2], [q1, q2]);
            Ok(Value::Bool(prod.0 == Fq12::ONE))
        })(),
        "BLS12_381.hash_to_g1" => (|| {
            if pos_args.is_empty() || pos_args.len() > 2 {
                return Err(
                    "BLS12_381.hash_to_g1(msg, dst?) expects 1 or 2 arguments".to_string(),
                );
            }
            let msg = value_to_bytes_compact(&pos_args[0])?;
            if let Some(dst_val) = pos_args.get(1) {
                let dst = value_to_bytes_compact(dst_val)?;
                let pt = bls_hash_to_g1_affine_with_dst(&msg, &dst)?;
                Ok(make_bls_g1_point(pt.into_group()))
            } else {
                Ok(make_bls_g1_point(bls_hash_to_g1(&msg)?))
            }
        })(),
        "BLS12_381.sign" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.sign(sk, msg) expects 2 args".to_string());
            }
            let sk = value_to_bls_fr(&pos_args[0])?;
            let msg = value_to_bytes_compact(&pos_args[1])?;
            let h_m = bls_hash_to_g1_affine(&msg)?;
            Ok(make_bls_g1_point(h_m.mul_bigint(sk.into_bigint())))
        })(),
        "BLS12_381.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("BLS12_381.verify(pk_g2, msg, sig_g1) expects 3 args".to_string());
            }
            let Ok(pk) = value_to_bls_g2_affine(&pos_args[0]) else {
                return Ok(Value::Bool(false));
            };
            if pk.is_zero() {
                return Ok(Value::Bool(false));
            }
            let msg = value_to_bytes_compact(&pos_args[1])?;
            let Ok(sig) = value_to_bls_g1_affine(&pos_args[2]) else {
                return Ok(Value::Bool(false));
            };
            let h_m = bls_hash_to_g1_affine(&msg)?;
            // Single final exponentiation via multi_pairing: e(-sig, G2) * e(H(m), pk) == 1_GT.
            let g1s = [BlsG1Prepared::from(-sig), BlsG1Prepared::from(h_m)];
            let g2s = [bls_g2_gen_prepared().clone(), BlsG2Prepared::from(pk)];
            let prod = Bls12_381::multi_pairing(g1s, g2s);
            Ok(Value::Bool(prod.0 == Fq12::ONE))
        })(),
        "ElGamal.keygen" => (|| {
            let curve = match pos_args.first() {
                None => "Ristretto255",
                Some(v) => match is_curve_namespace(v) {
                    Some("Ristretto255") => "Ristretto255",
                    Some("P256") => "P256",
                    Some(other) => {
                        return Err(format!(
                            "ElGamal.keygen: unsupported curve '{other}' (supported: Ristretto255, P256)"
                        ));
                    }
                    None => match v {
                        Value::Str(s) if s == "Ristretto255" => "Ristretto255",
                        Value::Str(s) if s == "P256" => "P256",
                        Value::Str(s) => {
                            return Err(format!(
                                "ElGamal.keygen: unsupported curve '{s}' (supported: Ristretto255, P256)"
                            ));
                        }
                        other => {
                            return Err(format!(
                                "ElGamal.keygen: expected a curve namespace (Ristretto255 or P256), got {}",
                                other.type_name()
                            ));
                        }
                    },
                },
            };
            let order = ec_order_for_curve(curve);
            let nbytes = 32;
            let mut buf = vec![0u8; nbytes];
            session.rng.fill_bytes(&mut buf);
            let mut sk = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), &order);
            if sk.is_zero() {
                sk = BigInt::one();
            }
            let g = curve_generator(curve);
            let pk = ec_scalar_mul(&g, &sk)?;
            Ok(Value::Tuple(vec![pk, bigint_to_value(sk)]))
        })(),
        "ElGamal.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("ElGamal.encrypt(pk, m) expects 2 args".to_string());
            }
            let pk = &pos_args[0];
            let curve = ec_curve_name(pk).ok_or("ElGamal.encrypt pk must be an EC point")?;
            if !ec_is_on_curve(pk)? {
                return Err("ElGamal.encrypt pk must lie on its curve".to_string());
            }
            if ec_is_identity(pk) {
                return Err("ElGamal.encrypt: identity public key is rejected".to_string());
            }
            let m = value_to_bigint(&pos_args[1])?;
            let order = ec_order_for_curve(curve);
            let nbytes = if curve == "P384" { 48 } else { 32 };
            let mut buf = vec![0u8; nbytes];
            let r = loop {
                session.rng.fill_bytes(&mut buf);
                let cand = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), &order);
                if !cand.is_zero() {
                    break cand;
                }
            };
            let g = curve_generator(curve);
            let c1 = ec_scalar_mul(&g, &r)?;
            let gm = ec_scalar_mul(&g, &m)?;
            let pkr = ec_scalar_mul(pk, &r)?;
            let c2 = ec_add(&gm, &pkr)?;
            Ok(Value::Tuple(vec![c1, c2]))
        })(),
        "ElGamal.decrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("ElGamal.decrypt(sk, ct, max_m?) expects 2 or 3 args".to_string());
            }
            let sk = value_to_bigint(&pos_args[0])?;
            let (c1, c2) = match &pos_args[1] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (&t[0], &t[1]),
                _ => return Err("ElGamal.decrypt ct must be (c1, c2)".to_string()),
            };
            let curve = ec_curve_name(c1).ok_or("ElGamal.decrypt c1 must be an EC point")?;
            if ec_curve_name(c2) != Some(curve) || !ec_is_on_curve(c1)? || !ec_is_on_curve(c2)? {
                return Err("ElGamal.decrypt ciphertext points must be valid on the same curve".to_string());
            }
            let order = ec_order_for_curve(curve);
            if mod_norm(&sk, &order).is_zero() {
                return Err("ElGamal.decrypt: zero secret key is rejected".to_string());
            }
            let shared = ec_scalar_mul(c1, &sk)?;
            let gm = ec_add(c2, &ec_neg(&shared)?)?;
            let g = curve_generator(curve);
            let max_m = pos_args.get(2).and_then(|v| v.as_i128().ok()).unwrap_or(256);
            let mut cur = curve_identity(curve);
            for m in 0..=max_m {
                if ec_points_equal(&cur, &gm) {
                    return Ok(Value::Int(m));
                }
                cur = ec_add(&cur, &g)?;
            }
            Err("ElGamal.decrypt: small discrete log not found in bound".to_string())
        })(),
        "ElGamal.ThresholdExp" => (|| {
            let curve = pos_args
                .first()
                .and_then(is_curve_namespace)
                .unwrap_or("Ristretto255");
            let threshold_args = if pos_args.len() > 1 {
                &pos_args[1..]
            } else {
                &[][..]
            };
            let threshold = parse_threshold_exp_threshold(threshold_args)?;
            Ok(make_threshold_exp_instance(curve, &threshold))
        })(),
        "ZKP.sim_prove" => sim_prove_zkp_call(pos_args, &mut session.rng),
        "ZKP.prove" | "SigmaBullets.prove" => (|| {
            if pos_args.len() == 2 {
                build_zkp_proof("sigma", &pos_args[0], &pos_args[1])
            } else if pos_args.len() == 3 {
                let tag = match &pos_args[0] {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                };
                build_zkp_proof(&tag, &pos_args[1], &pos_args[2])
            } else {
                Err(format!("{name} expects 2 or 3 arguments"))
            }
        })(),
        "ZKP.verify" | "SigmaBullets.verify" => (|| {
            if pos_args.len() == 2 {
                Ok(Value::Bool(verify_zkp_proof_ex(
                    "sigma",
                    false,
                    &pos_args[0],
                    &pos_args[1],
                )?))
            } else if pos_args.len() == 3 {
                let tag = match &pos_args[0] {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                };
                Ok(Value::Bool(verify_zkp_proof_ex(
                    &tag,
                    true,
                    &pos_args[1],
                    &pos_args[2],
                )?))
            } else {
                Err(format!("{name} expects 2 or 3 arguments"))
            }
        })(),
        "ZKP.extract" => extract_zkp_call(pos_args),
        "SigmaBullets.pedersen_commit" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.pedersen_commit(v, r) expects 2 scalars".to_string());
            }
            let v = value_to_bigint(&pos_args[0])?;
            let r = value_to_bigint(&pos_args[1])?;
            Ok(sigma_pedersen_commit(&v, &r))
        })(),
        "SigmaBullets.prove_ipa" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.prove_ipa(a_vec, b_vec) expects 2 lists".to_string());
            }
            let (Value::List(a_vals), Value::List(b_vals)) = (&pos_args[0], &pos_args[1]) else {
                return Err("SigmaBullets.prove_ipa expects list arguments".to_string());
            };
            let a_vec: Result<Vec<BigInt>, String> = a_vals.iter().map(value_to_bigint).collect();
            let b_vec: Result<Vec<BigInt>, String> = b_vals.iter().map(value_to_bigint).collect();
            sigma_prove_ipa(&a_vec?, &b_vec?)
        })(),
        "SigmaBullets.verify_ipa" => (|| {
            if pos_args.len() == 1 {
                Ok(Value::Bool(sigma_verify_ipa(&pos_args[0], None)?))
            } else if pos_args.len() == 2 {
                let commit_bytes = pos_args[0].as_bytes()?;
                Ok(Value::Bool(sigma_verify_ipa(
                    &pos_args[1],
                    Some(&commit_bytes),
                )?))
            } else {
                Err("SigmaBullets.verify_ipa(proof) expects 1 or 2 args".to_string())
            }
        })(),
        _ => return None,
    };
    Some(res)
}

use crate::eval::EvalSession;
use crate::stdlib::crypto::{self, EdPoint};
use crate::stdlib::{value_to_bigint, value_to_bytes_compact};
use crate::value::Value;
use ark_bls12_381::Bls12_381;
use ark_ec::pairing::Pairing;
use num_traits::{One, Zero};
use sha2::{Digest, Sha256};

use super::runtime::PURE_MEMO_CACHE;

pub(super) fn call_crypto(
    name: &str,
    pos_args: &[Value],
    _session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "__l0_matrix_2x2_flat" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_matrix_2x2_flat(key) expects 1 arg")?;
            let parsed: Result<[i128; 4], String> = match v {
                Value::Matrix {
                    rows: 2,
                    cols: 2,
                    data,
                    ..
                } if data.len() == 4 => (|| {
                    Ok([
                        data[0].as_i128()?,
                        data[1].as_i128()?,
                        data[2].as_i128()?,
                        data[3].as_i128()?,
                    ])
                })(),
                Value::List(rows) if rows.len() == 2 => match (&rows[0], &rows[1]) {
                    (Value::List(r0), Value::List(r1)) if r0.len() == 2 && r1.len() == 2 => {
                        (|| {
                            Ok([
                                r0[0].as_i128()?,
                                r0[1].as_i128()?,
                                r1[0].as_i128()?,
                                r1[1].as_i128()?,
                            ])
                        })()
                    }
                    _ => Err("not 2x2".to_string()),
                },
                Value::List(flat) if flat.len() == 4 => (|| {
                    Ok([
                        flat[0].as_i128()?,
                        flat[1].as_i128()?,
                        flat[2].as_i128()?,
                        flat[3].as_i128()?,
                    ])
                })(),
                _ => Err("not 2x2".to_string()),
            };
            match parsed {
                Ok([a, b, c, d]) => Ok(Value::Tuple(vec![
                    Value::Bool(true),
                    Value::List(vec![
                        Value::Int(a),
                        Value::Int(b),
                        Value::Int(c),
                        Value::Int(d),
                    ]),
                ])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::List(Vec::new()),
                ])),
            }
        })(),
        "__l0_ec_ristretto_bsgs" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_ec_ristretto_bsgs(target_pt, bound) expects 2 args".to_string());
            }
            let target = EdPoint::from_value(&pos_args[0])?;
            let bound = i64::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "__l0_ec_ristretto_bsgs bound out of i64 range".to_string())?;
            match crate::stdlib::frontier::ipfe_bsgs_solve(target, bound) {
                Some(val) => Ok(Value::Tuple(vec![
                    Value::Bool(true),
                    Value::Int(val as i128),
                ])),
                None => Ok(Value::Tuple(vec![Value::Bool(false), Value::Int(0)])),
            }
        })(),
        "__l0_ec_batch_ipfe_enc" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_ec_batch_ipfe_enc(h_list, x_list, r) expects 3 args".to_string());
            }
            let Value::List(h_vals) = &pos_args[0] else {
                return Err("__l0_ec_batch_ipfe_enc expects h_list as List".to_string());
            };
            let Value::List(x_vals) = &pos_args[1] else {
                return Err("__l0_ec_batch_ipfe_enc expects x_list as List".to_string());
            };
            if h_vals.len() != x_vals.len() {
                return Err("__l0_ec_batch_ipfe_enc length mismatch".to_string());
            }
            let r = value_to_bigint(&pos_args[2])?;
            let g_pt = EdPoint::generator();
            let mut pts = Vec::with_capacity(h_vals.len() + 1);
            pts.push(EdPoint::mul_base(&r));
            for (hv, xv) in h_vals.iter().zip(x_vals.iter()) {
                let h_i = EdPoint::from_value(hv)?;
                let x_i = value_to_bigint(xv)?;
                let rh_i = h_i.mul_scalar(&r);
                let gx_i = g_pt.mul_public_scalar(&x_i);
                pts.push(rh_i.add(gx_i));
            }
            let mut vals = EdPoint::batch_to_values(&pts);
            let ct0 = vals.remove(0);
            Ok(Value::Tuple(vec![ct0, Value::List(vals)]))
        })(),
        "__l0_ec_ristretto_msm" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_ec_ristretto_msm(scalars, pts) expects 2 args".to_string());
            }
            let Value::List(scalars) = &pos_args[0] else {
                return Err("__l0_ec_ristretto_msm expects scalars as List".to_string());
            };
            let Value::List(pts) = &pos_args[1] else {
                return Err("__l0_ec_ristretto_msm expects pts as List".to_string());
            };
            if scalars.len() != pts.len() {
                return Err("__l0_ec_ristretto_msm length mismatch".to_string());
            }
            let mut acc = EdPoint::ID;
            for (sv, pv) in scalars.iter().zip(pts.iter()) {
                let s = value_to_bigint(sv)?;
                if s.is_zero() {
                    continue;
                }
                let pt = EdPoint::from_value(pv)?;
                if s.is_one() {
                    acc = acc.add(pt);
                } else {
                    acc = acc.add(pt.mul_public_scalar(&s));
                }
            }
            Ok(acc.to_value())
        })(),
        "__l0_ec_ed_encode" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_ec_ed_encode(pt) expects 1 arg")?;
            Ok(Value::Bytes(crypto::ed_encode_value_point(v)?.to_vec()))
        })(),
        "__l0_ec_ed_decode_subgroup" => (|| {
            let bs = pos_args
                .first()
                .ok_or("__l0_ec_ed_decode_subgroup(bs) expects 1 arg")?
                .as_bytes()?;
            match crypto::ed_decode_subgroup_to_value(&bs) {
                Ok(pt) => Ok(Value::Tuple(vec![Value::Bool(true), pt])),
                Err(_) => Ok(Value::Tuple(vec![Value::Bool(false), Value::Unit])),
            }
        })(),
        "__l0_ec_hash_to_ristretto" => (|| {
            let dom = pos_args
                .first()
                .ok_or("__l0_ec_hash_to_ristretto(domain_bytes) expects 1 arg")?
                .as_bytes()?;
            Ok(crypto::hash_to_ristretto_value(&dom))
        })(),
        "__l0_cache_get" => (|| {
            let key = pos_args
                .first()
                .ok_or("__l0_cache_get(key_bytes) expects 1 arg")?
                .as_bytes()?;
            let hit = PURE_MEMO_CACHE.with(|c| c.borrow().get(&key).cloned());
            match hit {
                Some(v) => Ok(Value::Tuple(vec![Value::Bool(true), v])),
                None => Ok(Value::Tuple(vec![Value::Bool(false), Value::Unit])),
            }
        })(),
        "__l0_cache_set" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_cache_set(key_bytes, val) expects 2 args".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let val = pos_args[1].clone();
            PURE_MEMO_CACHE.with(|c| {
                let mut map = c.borrow_mut();
                if map.len() >= 64 {
                    map.clear();
                }
                map.insert(key, val);
            });
            Ok(Value::Unit)
        })(),
        "__l0_bls_multi_pairing" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_bls_multi_pairing(g1_list, g2_list) expects 2 args".to_string());
            }
            let Value::List(g1_vals) = &pos_args[0] else {
                return Err("__l0_bls_multi_pairing expects g1_list as List".to_string());
            };
            let Value::List(g2_vals) = &pos_args[1] else {
                return Err("__l0_bls_multi_pairing expects g2_list as List".to_string());
            };
            if g1_vals.len() != g2_vals.len() {
                return Err("__l0_bls_multi_pairing length mismatch".to_string());
            }
            let mut g1s = Vec::with_capacity(g1_vals.len());
            let mut g2s = Vec::with_capacity(g2_vals.len());
            for v in g1_vals {
                g1s.push(crypto::value_to_bls_g1_affine(v)?);
            }
            for v in g2_vals {
                g2s.push(crypto::value_to_bls_g2_affine(v)?);
            }
            let gt = Bls12_381::multi_pairing(g1s, g2s);
            Ok(crypto::make_bls_gt_point(gt))
        })(),
        "__l0_bls_gt_bytes" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_bls_gt_bytes(gt) expects 1 arg")?;
            Ok(Value::Bytes(crypto::serialize_bls_gt_bytes(v)?))
        })(),
        "__l0_bls_is_g1" => (|| {
            let v = pos_args.first().ok_or("__l0_bls_is_g1(v) expects 1 arg")?;
            Ok(Value::Bool(crypto::value_to_bls_g1_affine(v).is_ok()))
        })(),
        "__l0_bls_is_g2" => (|| {
            let v = pos_args.first().ok_or("__l0_bls_is_g2(v) expects 1 arg")?;
            Ok(Value::Bool(crypto::value_to_bls_g2_affine(v).is_ok()))
        })(),
        "__l0_merkle_blake3_parallel" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_merkle_blake3_parallel(leaves) expects 1 arg")?;
            let items = match v {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "__l0_merkle_blake3_parallel expects a list of leaves, got {}",
                        other.type_name()
                    ));
                }
            };
            let mut leaves_bytes = Vec::with_capacity(items.len());
            for item in items {
                leaves_bytes.push(value_to_bytes_compact(item)?);
            }
            Ok(Value::Bytes(crate::gpu_kernels::merkle_root_blake3(
                &leaves_bytes,
            )))
        })(),
        "__l0_des_block" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_des_block(block8, key8, decrypt_bool) expects 3 args".to_string());
            }
            let blk: [u8; 8] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "__l0_des_block requires an 8-byte block".to_string())?;
            let key: [u8; 8] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "__l0_des_block requires an 8-byte key".to_string())?;
            let decrypt = pos_args[2].as_bool()?;
            Ok(Value::Bytes(
                crate::stdlib::legacy::des_block(blk, key, decrypt).to_vec(),
            ))
        })(),
        "__l0_repeat_byte" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_repeat_byte(byte_val, count) expects 2 args".to_string());
            }
            let b = pos_args[0].as_u8()?;
            let n = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "__l0_repeat_byte count must be non-negative".to_string())?;
            Ok(Value::Bytes(vec![b; n]))
        })(),
        "__l0_concat_bytes" => (|| {
            let Value::List(parts) = pos_args
                .first()
                .ok_or("__l0_concat_bytes(parts) expects 1 List arg")?
            else {
                return Err("__l0_concat_bytes expects a List".to_string());
            };
            let mut total = 0usize;
            for p in parts {
                if let Value::Bytes(bs) = p {
                    total += bs.len();
                }
            }
            let mut out = Vec::with_capacity(total);
            for p in parts {
                match p {
                    Value::Bytes(bs) => out.extend_from_slice(bs),
                    other => out.extend_from_slice(&other.as_bytes()?),
                }
            }
            Ok(Value::Bytes(out))
        })(),
        "__l0_sw_pke_register_obf" => (|| {
            if pos_args.len() != 1 {
                return Err("__l0_sw_pke_register_obf(k_32) expects 1 arg".to_string());
            }
            let k_vec = pos_args[0].as_bytes()?;
            if k_vec.len() != 32 {
                return Err("__l0_sw_pke_register_obf expects 32-byte key".to_string());
            }
            let mut k = [0u8; 32];
            k.copy_from_slice(&k_vec);
            let handle = crate::stdlib::frontier::sw_pke_register_obf_program(&k);
            Ok(Value::Bytes(handle.to_vec()))
        })(),
        "__l0_sw_pke_eval_obf" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_sw_pke_eval_obf(handle_32, r_16) expects 2 args".to_string());
            }
            let handle_vec = pos_args[0].as_bytes()?;
            let handle = crate::stdlib::frontier::sw_pke_has_obf_program(&handle_vec)?;
            let r_vec = pos_args[1].as_bytes()?;
            let (t, pad_key) = crate::stdlib::frontier::sw_pke_eval_obf_program(&handle, &r_vec)?;
            Ok(Value::Tuple(vec![
                Value::Bytes(t.to_vec()),
                Value::Bytes(pad_key.to_vec()),
            ]))
        })(),
        "__l0_sha256_2" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_sha256_2(a, b) expects 2 args".to_string());
            }
            let mut h = Sha256::new();
            match &pos_args[0] {
                Value::Bytes(bs) => h.update(bs),
                Value::Str(s) => h.update(s.as_bytes()),
                other => h.update(&other.as_bytes()?),
            }
            match &pos_args[1] {
                Value::Bytes(bs) => h.update(bs),
                Value::Str(s) => h.update(s.as_bytes()),
                other => h.update(&other.as_bytes()?),
            }
            Ok(Value::Bytes(h.finalize().to_vec()))
        })(),
        "__l0_ggm_chain" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "__l0_ggm_chain(seed_32, path_16, start_depth) expects 3 args".to_string(),
                );
            }
            let seed_bs = pos_args[0].as_bytes()?;
            let path_bs = pos_args[1].as_bytes()?;
            let start = usize::try_from(pos_args[2].as_i128()?)
                .map_err(|_| "__l0_ggm_chain start_depth must be non-negative".to_string())?;
            if seed_bs.len() != 32 || path_bs.len() != 16 || start > 128 {
                return Err("__l0_ggm_chain invalid seed/path/start_depth".to_string());
            }
            let mut cur = [0u8; 32];
            cur.copy_from_slice(&seed_bs);
            for d in start..128 {
                let bit = (path_bs[d >> 3] >> (7 - (d & 7))) & 1;
                let mut h = Sha256::new();
                if bit == 0 {
                    h.update(b"ProofOven::GGM::L::");
                } else {
                    h.update(b"ProofOven::GGM::R::");
                }
                h.update(cur);
                cur = h.finalize().into();
            }
            Ok(Value::Bytes(cur.to_vec()))
        })(),
        "__l0_lwe_seq_chain" => (|| {
            if pos_args.len() != 5 {
                return Err("__l0_lwe_seq_chain(seed_A, v0, T, n, q) expects 5 args".to_string());
            }
            let seed_a = pos_args[0].as_bytes()?;
            if seed_a.len() != 32 {
                return Err("__l0_lwe_seq_chain requires 32-byte seed_A".to_string());
            }
            let Value::List(v0_vals) = &pos_args[1] else {
                return Err("__l0_lwe_seq_chain expects v0 as List".to_string());
            };
            let t = u64::try_from(pos_args[2].as_i128()?)
                .map_err(|_| "__l0_lwe_seq_chain T must be non-negative".to_string())?;
            let n = usize::try_from(pos_args[3].as_i128()?)
                .map_err(|_| "__l0_lwe_seq_chain n must be positive".to_string())?;
            let q = u64::try_from(pos_args[4].as_i128()?)
                .map_err(|_| "__l0_lwe_seq_chain q must be positive".to_string())?;
            if !(4..=256).contains(&n) {
                return Err("__l0_lwe_seq_chain requires 4 <= n <= 256".to_string());
            }
            if !(17..=1_073_741_823).contains(&q) {
                return Err("__l0_lwe_seq_chain requires 17 <= q <= 1073741823".to_string());
            }
            if t > 100_000 {
                return Err("__l0_lwe_seq_chain T exceeds limit (100000)".to_string());
            }
            if v0_vals.len() != n {
                return Err("__l0_lwe_seq_chain v0 length must equal n".to_string());
            }

            let mut cur = Vec::with_capacity(n);
            for item in v0_vals {
                let raw = item.as_i128()?;
                let m = raw.rem_euclid(q as i128) as u64;
                cur.push(m);
            }

            // Derive public negacyclic Ring-LWE row `a_row` and LWR offset `b_vec` deterministically from seed_A.
            let derive_zq = |domain: &[u8]| -> Vec<u64> {
                let mut vec = Vec::with_capacity(n);
                let mut blk_idx = 0u32;
                let mut pre = Vec::with_capacity(domain.len() + 32 + 12);
                while vec.len() < n {
                    pre.clear();
                    pre.extend_from_slice(domain);
                    pre.extend_from_slice(&seed_a);
                    pre.extend_from_slice(&(n as u32).to_be_bytes());
                    pre.extend_from_slice(&(q as u32).to_be_bytes());
                    pre.extend_from_slice(&blk_idx.to_be_bytes());
                    let digest = crypto::sha3_256_bytes(&pre);
                    for chunk in digest.chunks_exact(4) {
                        if vec.len() >= n {
                            break;
                        }
                        let w = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]) as u64;
                        vec.push(w % q);
                    }
                    blk_idx += 1;
                }
                vec
            };

            let a_row = derive_zq(b"ProofOven::LatticeTLP::A::");
            let b_vec = derive_zq(b"ProofOven::LatticeTLP::B::");
            let q128 = q as u128;
            let mut next = vec![0u64; n];

            // T sequential iterated negacyclic Ring-LWE + non-linear LWR-rounding steps.
            for step in 0..t {
                let step_mix = (step + 1) % q;
                for i in 0..n {
                    let mut pos: u128 = 0;
                    let mut neg: u128 = 0;
                    for k in 0..=i {
                        pos += (a_row[i - k] as u128) * (cur[k] as u128);
                    }
                    for k in (i + 1)..n {
                        neg += (a_row[n + i - k] as u128) * (cur[k] as u128);
                    }
                    let p_mod = (pos % q128) as u64;
                    let n_mod = (neg % q128) as u64;
                    let u_i = if p_mod >= n_mod {
                        p_mod - n_mod
                    } else {
                        q - (n_mod - p_mod)
                    };
                    let x = (u_i + b_vec[i] + step_mix) % q;
                    let sq = ((x as u128 * x as u128) % q128) as u64;
                    let rnd = x >> 2;
                    next[i] = (x + sq + rnd) % q;
                }
                std::mem::swap(&mut cur, &mut next);
            }

            Ok(Value::List(
                cur.into_iter().map(|v| Value::Int(v as i128)).collect(),
            ))
        })(),
        _ => return None,
    };
    Some(res)
}

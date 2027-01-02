use super::gf::{gf_mul_u8, gf_poly_is_irreducible, make_gf_field, make_mod_ring};
use super::number_theory::{
    crt_big, egcd_big, find_generator_big, is_prime_big, is_primitive_root_big, mod_inv_big,
    mod_pow_big, require_positive_modulus, totient_big_budget,
};
use super::poly::{
    intt_negacyclic_3329, intt_negacyclic_mod, lagrange_interp_at, lagrange_interp_coeffs,
    ntt_negacyclic_3329, ntt_negacyclic_mod, parse_points_arg, poly_eval_mod, FIPS203_Q,
};
use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, default_field_prime, value_to_bigint, value_to_f64};
use crate::value::Value;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub(super) fn call(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "crt" => (|| {
            // Support both crt([(r, m), ...]) and crt([r1, r2, ...], [m1, m2, ...])
            if pos_args.len() == 2 {
                let rs = match &pos_args[0] {
                    Value::List(xs) => xs,
                    _ => return Err("crt(rems, mods) expects two lists".to_string()),
                };
                let ms = match &pos_args[1] {
                    Value::List(xs) => xs,
                    _ => return Err("crt(rems, mods) expects two lists".to_string()),
                };
                if rs.len() != ms.len() {
                    return Err("crt lists must have equal length".to_string());
                }
                let pairs = rs
                    .iter()
                    .zip(ms.iter())
                    .map(|(r, m)| Ok((value_to_bigint(r)?, value_to_bigint(m)?)))
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(bigint_to_value(crt_big(&pairs)?))
            } else if pos_args.len() == 1 {
                let items = match &pos_args[0] {
                    Value::List(xs) => xs,
                    _ => return Err("crt([(r, m), ...]) expects a list of pairs".to_string()),
                };
                let pairs = items
                    .iter()
                    .map(|item| match item {
                        Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                            Ok((value_to_bigint(&t[0])?, value_to_bigint(&t[1])?))
                        }
                        other => Err(format!("crt pair must be (r, m), got {other}")),
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(bigint_to_value(crt_big(&pairs)?))
            } else {
                Err("crt expects 1 argument (list of pairs) or 2 arguments (rems, mods)".to_string())
            }
        })(),
        "egcd" => (|| {
            if pos_args.len() != 2 {
                return Err("egcd(a, b) expects 2 arguments".to_string());
            }
            let a = value_to_bigint(&pos_args[0])?;
            let b = value_to_bigint(&pos_args[1])?;
            let (g, x, y) = egcd_big(&a, &b);
            Ok(Value::Tuple(vec![
                bigint_to_value(g),
                bigint_to_value(x),
                bigint_to_value(y),
            ]))
        })(),
        "mod_inv" => (|| {
            if pos_args.len() != 2 {
                return Err("mod_inv(a, m) expects 2 arguments".to_string());
            }
            let a = value_to_bigint(&pos_args[0])?;
            let m = value_to_bigint(&pos_args[1])?;
            Ok(bigint_to_value(mod_inv_big(&a, &m)?))
        })(),
        "mod_pow" => (|| {
            if pos_args.len() != 3 {
                return Err("mod_pow(base, exp, m) expects 3 arguments".to_string());
            }
            let base = value_to_bigint(&pos_args[0])?;
            let exp = value_to_bigint(&pos_args[1])?;
            let m = value_to_bigint(&pos_args[2])?;
            Ok(bigint_to_value(mod_pow_big(&base, &exp, &m)?))
        })(),
        "is_prime" => (|| {
            let n = value_to_bigint(pos_args.first().ok_or("is_prime expects 1 argument")?)?;
            Ok(Value::Bool(is_prime_big(&n)))
        })(),
        "gcd" => (|| {
            if pos_args.len() != 2 {
                return Err("gcd(a, b) expects 2 arguments".to_string());
            }
            let a = value_to_bigint(&pos_args[0])?.abs();
            let b = value_to_bigint(&pos_args[1])?.abs();
            Ok(bigint_to_value(a.gcd(&b)))
        })(),
        "lcm" => (|| {
            if pos_args.len() != 2 {
                return Err("lcm(a, b) expects 2 arguments".to_string());
            }
            let a = value_to_bigint(&pos_args[0])?.abs();
            let b = value_to_bigint(&pos_args[1])?.abs();
            if a.is_zero() || b.is_zero() {
                Ok(Value::Int(0))
            } else {
                Ok(bigint_to_value(a.lcm(&b)))
            }
        })(),
        "totient" => (|| {
            if pos_args.len() != 1 {
                return Err("totient(n) expects 1 argument".to_string());
            }
            let n = value_to_bigint(&pos_args[0])?;
            Ok(bigint_to_value(totient_big_budget(
                &n,
                session.opts.max_steps,
            )?))
        })(),
        "is_primitive_root" => (|| {
            if pos_args.len() != 2 {
                return Err("is_primitive_root(g, p) expects 2 arguments".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let p = value_to_bigint(&pos_args[1])?;
            Ok(Value::Bool(is_primitive_root_big(&g, &p)?))
        })(),
        "find_generator" => (|| {
            if pos_args.len() != 1 {
                return Err("find_generator(p) expects 1 argument".to_string());
            }
            let p = value_to_bigint(&pos_args[0])?;
            Ok(bigint_to_value(find_generator_big(&p)?))
        })(),
        "GF" => (|| {
            if pos_args.is_empty() || pos_args.len() > 2 {
                return Err("GF(order, poly?) expects 1 or 2 arguments".to_string());
            }
            let order = value_to_bigint(&pos_args[0])?;
            let two = BigInt::from(2);
            if order < two || (&order & (&order - BigInt::one())) != BigInt::zero() {
                return Err(format!("GF order must be a power of 2 >= 2, got {order}"));
            }
            let deg_u64 = order.bits() - 1;
            if deg_u64 == 0 || deg_u64 > 64 {
                return Err(format!(
                    "GF(2^n) supports 1 <= n <= 64 (Value::GfElem is u64-backed), got n = {deg_u64}"
                ));
            }
            let deg = deg_u64 as u8;
            let poly: u64 = if let Some(p_arg) = pos_args.get(1) {
                let p_big = value_to_bigint(p_arg)?;
                if p_big.is_negative() {
                    return Err("GF polynomial must be non-negative".to_string());
                }
                let top = BigInt::from(1u8) << (deg as usize);
                let limit = &top << 1usize;
                if p_big >= limit || (&p_big & &top) == BigInt::zero() {
                    let actual_deg = p_big.bits().saturating_sub(1);
                    return Err(format!(
                        "GF(2^{deg}) polynomial 0x{p_big:x} has degree {actual_deg}, expected degree {deg} (top bit 0x{top:x} must be present and no higher bits allowed)"
                    ));
                }
                let low_big = &p_big - &top;
                let low = low_big.to_u64().unwrap_or(0);
                if deg > 1 && (low & 1) == 0 {
                    return Err(format!(
                        "GF(2^{deg}) polynomial 0x{:x} is reducible over GF(2) (constant bit must be 1)",
                        (1u128 << deg) | (low as u128)
                    ));
                }
                if !gf_poly_is_irreducible(deg, low) {
                    return Err(format!(
                        "GF(2^{deg}) polynomial 0x{:x} is reducible over GF(2)",
                        (1u128 << deg) | (low as u128)
                    ));
                }
                if deg < 64 {
                    (1u64 << deg) | low
                } else {
                    low
                }
            } else if deg == 8 {
                0x11B
            } else {
                return Err(format!(
                    "GF(2^{deg}) requires an explicit irreducible polynomial argument"
                ));
            };
            Ok(make_gf_field(deg, poly))
        })(),
        "Z" => (|| {
            if pos_args.len() != 1 {
                return Err("Z(n) expects 1 argument".to_string());
            }
            let n = value_to_bigint(&pos_args[0])?;
            if n <= BigInt::zero() {
                return Err(format!("Z(n) modulus must be positive, got {n}"));
            }
            Ok(make_mod_ring(n))
        })(),
        "abs" => (|| {
            let v = pos_args.first().ok_or("abs expects 1 argument")?;
            match v {
                Value::Int(n) => match n.checked_abs() {
                    Some(a) => Ok(Value::Int(a)),
                    None => Ok(bigint_to_value(-BigInt::from(*n))),
                },
                Value::BigInt(b) => Ok(bigint_to_value(b.abs())),
                Value::Float(x) => Ok(Value::Float(x.abs())),
                other => Err(format!("abs unsupported for {}", other.type_name())),
            }
        })(),
        "min" | "max" => (|| {
            let is_max = name == "max";
            let items: &[Value] = if pos_args.len() == 1 {
                if let Value::List(xs) = &pos_args[0] {
                    if xs.is_empty() {
                        return Err(format!("{name} of empty list"));
                    }
                    xs.as_slice()
                } else {
                    return Err(format!("{name} expects at least 2 args or a list"));
                }
            } else {
                if pos_args.len() < 2 {
                    return Err(format!("{name} expects at least 2 args or a list"));
                }
                pos_args
            };

            // Use exact BigInt comparison whenever all elements are exact integers (Int/BigInt),
            // avoiding 53-bit f64 precision loss. Fall back to f64 only when floats/other numerics appear.
            if items
                .iter()
                .all(|v| matches!(v, Value::Int(_) | Value::BigInt(_)))
            {
                let mut best_idx = 0usize;
                let mut best_big = value_to_bigint(&items[0])?;
                for (i, x) in items.iter().enumerate().skip(1) {
                    let cur = value_to_bigint(x)?;
                    let better = if is_max {
                        cur > best_big
                    } else {
                        cur < best_big
                    };
                    if better {
                        best_idx = i;
                        best_big = cur;
                    }
                }
                return Ok(items[best_idx].clone());
            }

            let mut best_idx = 0usize;
            let mut best_f = value_to_f64(&items[0])?;
            for (i, x) in items.iter().enumerate().skip(1) {
                let cur = value_to_f64(x)?;
                let better = if is_max { cur > best_f } else { cur < best_f };
                if better {
                    best_idx = i;
                    best_f = cur;
                }
            }
            Ok(items[best_idx].clone())
        })(),
        "gf_mul" => (|| {
            if pos_args.len() != 2 {
                return Err("gf_mul(a, b) expects 2 arguments".to_string());
            }
            let a = (pos_args[0].as_i128()?.rem_euclid(256)) as u8;
            let b = (pos_args[1].as_i128()?.rem_euclid(256)) as u8;
            Ok(Value::Int(gf_mul_u8(a, b) as i128))
        })(),
        "poly_eval" => (|| {
            if pos_args.len() < 2 {
                return Err("poly_eval(coeffs, x, p?) expects at least 2 arguments".to_string());
            }
            let coeffs = match &pos_args[0] {
                Value::List(xs) => xs
                    .iter()
                    .map(value_to_bigint)
                    .collect::<Result<Vec<_>, _>>()?,
                _ => return Err("poly_eval coeffs must be a list".to_string()),
            };
            let x = value_to_bigint(&pos_args[1])?;
            let p = pos_args
                .get(2)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            require_positive_modulus(&p)?;
            Ok(bigint_to_value(poly_eval_mod(&coeffs, &x, &p)))
        })(),
        "lagrange_interp" => (|| {
            // Supports both lagrange_interp(points) -> poly coeffs AND lagrange_interp(points, x, p?) -> y
            let pts = parse_points_arg(pos_args.first().ok_or("lagrange_interp expects points")?)?;
            match pos_args.len() {
                1 => {
                    let p = default_field_prime();
                    let coeffs = lagrange_interp_coeffs(&pts, &p)?;
                    Ok(Value::List(coeffs.into_iter().map(bigint_to_value).collect()))
                }
                2 => {
                    let x = value_to_bigint(&pos_args[1])?;
                    let p = default_field_prime();
                    Ok(bigint_to_value(lagrange_interp_at(&pts, &x, &p)?))
                }
                _ => {
                    let x = value_to_bigint(&pos_args[1])?;
                    let p = value_to_bigint(&pos_args[2])?;
                    Ok(bigint_to_value(lagrange_interp_at(&pts, &x, &p)?))
                }
            }
        })(),
        "ntt" | "intt" => (|| {
            if pos_args.is_empty() || pos_args.len() > 2 {
                return Err(format!("{name}(coeffs, mod?) expects 1 or 2 arguments"));
            }
            let coeffs_val = &pos_args[0];
            let items = match coeffs_val {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "{name} expects a list of integers, got {}",
                        other.type_name()
                    ));
                }
            };
            let device = named_args
                .iter()
                .find(|(k, _)| k == "device")
                .and_then(|(_, v)| v.as_str().ok())
                .unwrap_or(session.opts.device.as_str())
                .to_string();
            let _ = crate::gpu_kernels::DeviceMode::parse(&device)?;
            let warning = crate::gpu_kernels::device_fallback_warning(&device);
            let out_vals: Vec<Value> = if let Some(q_arg) = pos_args.get(1) {
                let q = value_to_bigint(q_arg)?;
                let mut coeffs = Vec::with_capacity(items.len());
                for item in items {
                    coeffs.push(value_to_bigint(item)?);
                }
                let out = if name == "ntt" {
                    ntt_negacyclic_mod(&coeffs, &q)?
                } else {
                    intt_negacyclic_mod(&coeffs, &q)?
                };
                out.into_iter().map(bigint_to_value).collect()
            } else {
                let q_big = BigInt::from(FIPS203_Q);
                let mut coeffs = Vec::with_capacity(items.len());
                for item in items {
                    let b = value_to_bigint(item)?;
                    let r = super::number_theory::mod_norm(&b, &q_big);
                    coeffs.push(r.to_i64().unwrap_or(0));
                }
                let out = if name == "ntt" {
                    ntt_negacyclic_3329(&coeffs)?
                } else {
                    intt_negacyclic_3329(&coeffs)?
                };
                out.into_iter().map(|v| Value::Int(v as i128)).collect()
            };
            if let Some(w) = warning {
                if !session.warnings.contains(&w) {
                    session.warnings.push(w.clone());
                }
                session.logs.push(w);
            }
            Ok(Value::List(out_vals))
        })(),
        "merkle_root" => (|| {
            let leaves_val = pos_args
                .first()
                .ok_or("merkle_root(leaves) expects a list of leaves")?;
            let items = match leaves_val {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "merkle_root expects a list of leaves, got {}",
                        other.type_name()
                    ));
                }
            };
            let mut leaves = Vec::with_capacity(items.len());
            for item in items {
                leaves.push(crate::stdlib::value_to_bytes_compact_tagged(item)?);
            }
            let device = named_args
                .iter()
                .find(|(k, _)| k == "device")
                .and_then(|(_, v)| v.as_str().ok())
                .unwrap_or(session.opts.device.as_str())
                .to_string();
            let (root, warning) =
                crate::gpu_kernels::merkle_root_blake3_with_device(&leaves, &device);
            if let Some(w) = warning {
                if !session.warnings.contains(&w) {
                    session.warnings.push(w.clone());
                }
                session.logs.push(w);
            }
            Ok(Value::Bytes(root))
        })(),
        "batch_ec_mul" => (|| {
            if pos_args.len() < 2 {
                return Err(
                    "batch_ec_mul(curve, scalars) expects 2 arguments (curve, scalars)".to_string(),
                );
            }
            let curve_name = if let Some(c) = crate::stdlib::crypto::is_curve_namespace(&pos_args[0])
            {
                c.to_string()
            } else if let Ok(s) = pos_args[0].as_str() {
                s.to_string()
            } else if let Value::Map(m) = &pos_args[0] {
                m.get("curve")
                    .and_then(|v| v.as_str().ok())
                    .map(str::to_string)
                    .ok_or_else(|| {
                        "batch_ec_mul first argument must be a curve (P256|Ristretto255)"
                            .to_string()
                    })?
            } else {
                return Err(format!(
                    "batch_ec_mul first argument must be a curve (P256|Ristretto255), got {}",
                    pos_args[0].type_name()
                ));
            };
            let scalar_items = match &pos_args[1] {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "batch_ec_mul expects a list of scalars, got {}",
                        other.type_name()
                    ));
                }
            };
            let mut scalars = Vec::with_capacity(scalar_items.len());
            for item in scalar_items {
                scalars.push(value_to_bigint(item)?);
            }
            let device = named_args
                .iter()
                .find(|(k, _)| k == "device")
                .and_then(|(_, v)| v.as_str().ok())
                .unwrap_or(session.opts.device.as_str())
                .to_string();
            let (points, warning) = match curve_name.trim().to_ascii_lowercase().as_str() {
                "p256" | "p-256" | "secp256r1" => {
                    crate::gpu_kernels::batch_ec_mul_p256_with_device(&scalars, &device)
                }
                "ristretto255" | "ristretto" => {
                    crate::gpu_kernels::batch_ec_mul_ristretto_with_device(&scalars, &device)
                }
                other => {
                    return Err(format!(
                        "batch_ec_mul unsupported curve `{other}` (supported: P256, Ristretto255)"
                    ));
                }
            };
            if let Some(w) = warning {
                if !session.warnings.contains(&w) {
                    session.warnings.push(w.clone());
                }
                session.logs.push(w);
            }
            Ok(Value::List(points))
        })(),
        _ => return None,
    };
    Some(res)
}

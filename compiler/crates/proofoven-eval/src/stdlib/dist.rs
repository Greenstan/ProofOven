use crate::eval::EvalSession;
use crate::stdlib::{
    default_field_prime, set_dedup, value_key_string, value_to_bigint, value_to_f64,
};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::Zero;
use rand::Rng;
use rand::RngCore;
use std::collections::BTreeMap;

/// Sample a value from a domain, range, distribution call, or curve scalar descriptor.
pub fn sample_from_value(spec: &Value, session: &mut EvalSession) -> Result<Value, String> {
    match spec {
        Value::Map(m) => {
            let tag = m.get("__type").and_then(|v| v.as_str().ok()).unwrap_or("");
            match tag {
                "Range" => {
                    let start = m.get("start").ok_or("range missing start")?.as_i128()?;
                    let end = m.get("end").ok_or("range missing end")?.as_i128()?;
                    let inc = m.get("inclusive").and_then(|v| v.as_bool().ok()).unwrap_or(false);
                    let hi = if inc { end + 1 } else { end };
                    if hi <= start {
                        return Err(format!("cannot sample from empty range {start}..{hi}"));
                    }
                    let span = (hi - start) as u128;
                    let r = sample_u128_below(span, session) as i128;
                    Ok(Value::Int(start + r))
                }
                "Domain" => {
                    let kind = m.get("kind").and_then(|v| v.as_str().ok()).unwrap_or("");
                    if kind == "Bool" {
                        return Ok(Value::Bool(session.rng.r#gen::<bool>()));
                    }
                    if let Some(mod_v) = m.get("modulus") {
                        let p = value_to_bigint(mod_v)?;
                        return Ok(crate::stdlib::bigint_to_value(sample_bigint_below(
                            &p, session,
                        )));
                    }
                    // Elem / Nat / Int default 64-bit random
                    let v = session.rng.next_u64() as i128;
                    Ok(Value::Int(v))
                }
                "BitsDomain" => {
                    let bits = m.get("width").and_then(|v| v.as_i128().ok()).unwrap_or(64) as usize;
                    let nbytes = (bits + 7) / 8;
                    let mut buf = vec![0u8; nbytes];
                    session.rng.fill_bytes(&mut buf);
                    let rem = bits % 8;
                    if rem != 0 && !buf.is_empty() {
                        buf[0] &= (1u8 << rem) - 1;
                    }
                    if bits == 8 && nbytes == 1 {
                        Ok(Value::Int(buf[0] as i128))
                    } else {
                        Ok(Value::Bytes(buf))
                    }
                }
                "ArrayDomain" => {
                    let elem = m.get("elem").ok_or("ArrayDomain missing elem")?.clone();
                    let len = m.get("len").and_then(|v| v.as_i128().ok()).unwrap_or(0) as usize;
                    // Byte[n] produces Bytes(n) directly (matching Hex(...) and AES)
                    if let Value::Map(em) = &elem {
                        if matches!(em.get("kind"), Some(Value::Str(k)) if k == "Byte") {
                            let mut buf = vec![0u8; len];
                            session.rng.fill_bytes(&mut buf);
                            return Ok(Value::Bytes(buf));
                        }
                    }
                    let mut out = Vec::with_capacity(len);
                    for _ in 0..len {
                        out.push(sample_from_value(&elem, session)?);
                    }
                    Ok(Value::List(out))
                }
                "SetDomain" => {
                    let elem = m.get("elem").ok_or("SetDomain missing elem")?.clone();
                    let k = m.get("count").and_then(|v| v.as_i128().ok()).unwrap_or(4) as usize;
                    let mut out = Vec::with_capacity(k);
                    let mut attempts = 0usize;
                    while out.len() < k && attempts < k * 16 + 32 {
                        attempts += 1;
                        let candidate = sample_from_value(&elem, session)?;
                        if !out.iter().any(|x| crate::stdlib::values_equal(x, &candidate)) {
                            out.push(candidate);
                        }
                    }
                    Ok(Value::Set(set_dedup(out)))
                }
                "GFField" => {
                    let deg = m.get("deg").and_then(|v| v.as_i128().ok()).unwrap_or(8) as u8;
                    let poly = m.get("poly").and_then(|v| v.as_i128().ok()).unwrap_or(0x11b) as u64;
                    let mask = crate::stdlib::math::gf_mask(deg);
                    let val = session.rng.next_u64() & mask;
                    Ok(Value::GfElem { val, deg, poly })
                }
                "ModRing" => {
                    let mod_v = m.get("modulus").ok_or("ModRing missing modulus")?;
                    let p = value_to_bigint(mod_v)?;
                    if p <= BigInt::zero() {
                        return Err(format!("cannot sample from Z({p}): modulus must be positive"));
                    }
                    let val = sample_bigint_below(&p, session);
                    Ok(Value::ModInt { val, modulus: p })
                }
                "Dist" => {
                    let kind = m.get("kind").and_then(|v| v.as_str().ok()).unwrap_or("");
                    match kind {
                        "uniform" => {
                            let inner = m.get("spec").ok_or("uniform dist missing spec")?;
                            sample_from_value(inner, session)
                        }
                        "bernoulli" => {
                            let p = m.get("p").and_then(|v| value_to_f64(v).ok()).unwrap_or(0.5);
                            if !p.is_finite() || !(0.0..=1.0).contains(&p) {
                                return Err(format!("bernoulli(p) requires 0 <= p <= 1, got {p}"));
                            }
                            let u: f64 = session.rng.r#gen();
                            Ok(Value::Bool(u < p))
                        }
                        "cbd" => {
                            let eta_i = m.get("eta").and_then(|v| v.as_i128().ok()).unwrap_or(2);
                            if !(0..=10_000).contains(&eta_i) {
                                return Err(format!("cbd(eta) requires 0 <= eta <= 10000, got {eta_i}"));
                            }
                            Ok(Value::Int(sample_cbd(eta_i as usize, session)))
                        }
                        "discrete_gauss" => {
                            let sigma = m.get("sigma").and_then(|v| value_to_f64(v).ok()).unwrap_or(1.0);
                            if !sigma.is_finite() || sigma <= 0.0 {
                                return Err(format!("discrete_gauss(sigma) requires sigma > 0, got {sigma}"));
                            }
                            Ok(Value::Int(sample_discrete_gauss(sigma, session)))
                        }
                        "laplace" => {
                            let b = m.get("b").and_then(|v| value_to_f64(v).ok()).unwrap_or(1.0);
                            if !b.is_finite() || b <= 0.0 {
                                return Err(format!("laplace(b) requires scale > 0, got {b}"));
                            }
                            Ok(Value::Float(sample_laplace(b, session)))
                        }
                        _ => Err(format!("unknown distribution kind: {kind}")),
                    }
                }
                _ => Err(format!("cannot sample from map type '{tag}'")),
            }
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            if xs.is_empty() {
                return Err("cannot sample uniformly from empty collection".to_string());
            }
            let idx = sample_u128_below(xs.len() as u128, session) as usize;
            Ok(xs[idx].clone())
        }
        Value::Int(n) if *n > 0 => {
            let r = sample_u128_below(*n as u128, session) as i128;
            Ok(Value::Int(r))
        }
        Value::BigInt(b) if b > &BigInt::zero() => {
            Ok(crate::stdlib::bigint_to_value(sample_bigint_below(b, session)))
        }
        other => Err(format!("cannot sample uniformly from {}", other.type_name())),
    }
}

fn sample_u128_below(bound: u128, session: &mut EvalSession) -> u128 {
    if bound <= 1 {
        return 0;
    }
    let limit = u128::MAX - (u128::MAX % bound);
    loop {
        let hi = session.rng.next_u64() as u128;
        let lo = session.rng.next_u64() as u128;
        let val = (hi << 64) | lo;
        if val < limit {
            return val % bound;
        }
    }
}

pub fn sample_bigint_below(modulus: &BigInt, session: &mut EvalSession) -> BigInt {
    if modulus <= &BigInt::from(1) {
        return BigInt::zero();
    }
    // Rejection sample over the minimal bit width so the result is exactly uniform
    // (no modulo bias).
    let bits = modulus.bits() as usize;
    let nbytes = (bits + 7) / 8;
    let rem = bits % 8;
    let mask: u8 = if rem == 0 { 0xFF } else { (1u8 << rem) - 1 };
    loop {
        let mut buf = vec![0u8; nbytes];
        session.rng.fill_bytes(&mut buf);
        if rem != 0 && !buf.is_empty() {
            buf[0] &= mask;
        }
        let candidate = BigInt::from_bytes_be(Sign::Plus, &buf);
        if &candidate < modulus {
            return candidate;
        }
    }
}

fn sample_cbd(eta: usize, session: &mut EvalSession) -> i128 {
    let mut a = 0i128;
    let mut b = 0i128;
    for _ in 0..eta {
        a += if session.rng.r#gen::<bool>() { 1 } else { 0 };
        b += if session.rng.r#gen::<bool>() { 1 } else { 0 };
    }
    a - b
}

fn sample_discrete_gauss(sigma: f64, session: &mut EvalSession) -> i128 {
    let u1: f64 = (session.rng.r#gen::<f64>()).max(1e-12);
    let u2: f64 = session.rng.r#gen::<f64>();
    let z = (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos();
    (z * sigma).round() as i128
}

fn sample_laplace(b: f64, session: &mut EvalSession) -> f64 {
    let u: f64 = session.rng.r#gen::<f64>() - 0.5;
    let sgn = if u < 0.0 { -1.0 } else { 1.0 };
    -b * sgn * (1.0 - 2.0 * u.abs()).max(1e-12).ln()
}

pub fn make_range_value(start: i128, end: i128, inclusive: bool) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Range".to_string()));
    m.insert("start".to_string(), Value::Int(start));
    m.insert("end".to_string(), Value::Int(end));
    m.insert("inclusive".to_string(), Value::Bool(inclusive));
    Value::Map(m)
}

pub fn is_range_value(v: &Value) -> bool {
    matches!(v, Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Range"))
}

pub fn range_bounds(v: &Value) -> Result<(i128, i128, bool, bool), String> {
    let Value::Map(m) = v else {
        return Err("expected Range".to_string());
    };
    let start = m.get("start").ok_or("missing start")?.as_i128()?;
    let end = m.get("end").ok_or("missing end")?.as_i128()?;
    let inc = m.get("inclusive").and_then(|x| x.as_bool().ok()).unwrap_or(false);
    let rev = m.get("reversed").and_then(|x| x.as_bool().ok()).unwrap_or(false);
    Ok((start, end, inc, rev))
}

pub fn range_to_vec(v: &Value) -> Result<Vec<Value>, String> {
    let (start, end, inc, rev) = range_bounds(v)?;
    if !rev {
        return if inc {
            Ok((start..=end).map(Value::Int).collect())
        } else {
            Ok((start..end).map(Value::Int).collect())
        };
    }
    let nonempty = if inc { start <= end } else { start < end };
    if !nonempty {
        return Ok(Vec::new());
    }
    let mut first = if inc { end } else { end - 1 };
    let mut out = Vec::new();
    loop {
        out.push(Value::Int(first));
        if first == start {
            break;
        }
        first -= 1;
    }
    Ok(out)
}

fn empirical_probs(v: &Value) -> Result<BTreeMap<String, f64>, String> {
    match v {
        Value::Map(m) => {
            let mut out = BTreeMap::new();
            let mut sum = 0.0f64;
            for (k, val) in m {
                if k.starts_with("__") {
                    continue;
                }
                let p = value_to_f64(val)?;
                out.insert(k.clone(), p);
                sum += p;
            }
            if sum > 0.0 && (sum - 1.0).abs() > 1e-6 {
                for p in out.values_mut() {
                    *p /= sum;
                }
            }
            Ok(out)
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            if xs.is_empty() {
                return Err("cannot compute distribution over empty sample list".to_string());
            }
            let mut counts: BTreeMap<String, usize> = BTreeMap::new();
            for x in xs {
                *counts.entry(value_key_string(x)).or_insert(0) += 1;
            }
            let n = xs.len() as f64;
            Ok(counts
                .into_iter()
                .map(|(k, c)| (k, (c as f64) / n))
                .collect())
        }
        other => Err(format!("expected sample list or prob map, got {}", other.type_name())),
    }
}

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "uniform" => (|| {
            let spec = pos_args
                .first()
                .cloned()
                .unwrap_or_else(|| crate::stdlib::make_domain("F_p", Some(default_field_prime())));
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("Dist".to_string()));
            m.insert("kind".to_string(), Value::Str("uniform".to_string()));
            m.insert("spec".to_string(), spec);
            Ok(Value::Map(m))
        })(),
        "bernoulli" => (|| {
            let p = value_to_f64(pos_args.first().ok_or("bernoulli(p) expects 1 arg")?)?;
            if !p.is_finite() || !(0.0..=1.0).contains(&p) {
                return Err(format!("bernoulli(p) requires 0 <= p <= 1, got {p}"));
            }
            let u: f64 = session.rng.r#gen();
            Ok(Value::Bool(u < p))
        })(),
        "cbd" => (|| {
            let eta_i = pos_args.first().ok_or("cbd(eta) expects 1 arg")?.as_i128()?;
            if !(0..=10_000).contains(&eta_i) {
                return Err(format!("cbd(eta) requires 0 <= eta <= 10000, got {eta_i}"));
            }
            Ok(Value::Int(sample_cbd(eta_i as usize, session)))
        })(),
        "discrete_gauss" => (|| {
            let sigma = value_to_f64(pos_args.first().ok_or("discrete_gauss(sigma) expects 1 arg")?)?;
            if !sigma.is_finite() || sigma <= 0.0 {
                return Err(format!("discrete_gauss(sigma) requires sigma > 0, got {sigma}"));
            }
            Ok(Value::Int(sample_discrete_gauss(sigma, session)))
        })(),
        "laplace" => (|| {
            let b = value_to_f64(pos_args.first().ok_or("laplace(b) expects 1 arg")?)?;
            if !b.is_finite() || b <= 0.0 {
                return Err(format!("laplace(b) requires scale > 0, got {b}"));
            }
            Ok(Value::Float(sample_laplace(b, session)))
        })(),
        "choose" => (|| {
            if pos_args.len() < 2 {
                return Err("choose(xs, k) expects 2 arguments".to_string());
            }
            let mut items = match &pos_args[0] {
                Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => xs.clone(),
                _ => return Err("choose first arg must be a collection".to_string()),
            };
            let k = pos_args[1].as_i128()? as usize;
            if k > items.len() {
                return Err(format!("choose: k={k} exceeds collection length {}", items.len()));
            }
            let mut out = Vec::with_capacity(k);
            for i in 0..k {
                let j = i + (sample_u128_below((items.len() - i) as u128, session) as usize);
                items.swap(i, j);
                out.push(items[i].clone());
            }
            Ok(Value::List(out))
        })(),
        "tvd" => (|| {
            if pos_args.len() != 2 {
                return Err("tvd(d1, d2) expects 2 arguments".to_string());
            }
            let p1 = empirical_probs(&pos_args[0])?;
            let p2 = empirical_probs(&pos_args[1])?;
            let mut keys: Vec<String> = p1.keys().chain(p2.keys()).cloned().collect();
            keys.sort();
            keys.dedup();
            let sum_abs: f64 = keys
                .iter()
                .map(|k| (p1.get(k).copied().unwrap_or(0.0) - p2.get(k).copied().unwrap_or(0.0)).abs())
                .sum();
            Ok(Value::Float(0.5 * sum_abs))
        })(),
        "shannon_entropy" | "entropy" => (|| {
            let p = empirical_probs(pos_args.first().ok_or("entropy expects 1 arg")?)?;
            let h: f64 = p
                .values()
                .filter(|x| **x > 0.0)
                .map(|x| -x * x.log2())
                .sum();
            Ok(Value::Float(h))
        })(),
        "min_entropy" => (|| {
            let p = empirical_probs(pos_args.first().ok_or("min_entropy expects 1 arg")?)?;
            let max_p = p.values().copied().fold(0.0f64, f64::max);
            if max_p <= 0.0 {
                return Err("min_entropy undefined for empty distribution".to_string());
            }
            Ok(Value::Float(-max_p.log2()))
        })(),
        "hist" => (|| {
            let xs = match pos_args.first() {
                Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => xs,
                _ => return Err("hist expects a collection".to_string()),
            };
            let mut counts: BTreeMap<String, i128> = BTreeMap::new();
            for x in xs {
                let k = match x {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                };
                *counts.entry(k).or_insert(0) += 1;
            }
            Ok(Value::Map(
                counts.into_iter().map(|(k, c)| (k, Value::Int(c))).collect(),
            ))
        })(),
        _ => return None,
    };
    Some(res)
}

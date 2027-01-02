use crate::eval::EvalSession;
use crate::stdlib::{
    default_field_prime, value_key_string, value_to_bigint, value_to_f64,
};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::Zero;
use rand::Rng;
use rand::RngCore;
use std::collections::{BTreeMap, BTreeSet};

/// Maximum number of elements allowed when eagerly materializing a `Range` or domain collection.
pub const MAX_RANGE_MATERIALIZE: usize = 1_000_000;

/// Maximum concrete bit width allowed for sampling `Bits(N)` / `Bytes(N)` (128 KiB).
pub const MAX_CONCRETE_BITS: usize = 1_048_576;

/// Validate a `Bits(width)` width and return `(width_usize, nbytes)` without overflow/wraparound.
pub fn checked_bits_width(width: i128) -> Result<(usize, usize), String> {
    if width < 0 || width > MAX_CONCRETE_BITS as i128 {
        return Err(format!(
            "Bits(n) width out of range: {width} (must be in 0..={MAX_CONCRETE_BITS})"
        ));
    }
    let bits = usize::try_from(width)
        .map_err(|_| format!("Bits(n) width out of range: {width}"))?;
    let nbytes = bits
        .checked_add(7)
        .ok_or_else(|| format!("Bits(n) width overflow: {width}"))?
        / 8;
    Ok((bits, nbytes))
}

/// Validate a domain collection length (`ArrayDomain` / `SetDomain`).
pub fn checked_domain_len(len: i128, label: &str) -> Result<usize, String> {
    if len < 0 || len > MAX_RANGE_MATERIALIZE as i128 {
        return Err(format!(
            "{label} length out of range: {len} (must be in 0..={MAX_RANGE_MATERIALIZE})"
        ));
    }
    usize::try_from(len).map_err(|_| format!("{label} length out of range: {len}"))
}

/// Exact element count of a range `(start, end, inclusive)` using overflow-safe arithmetic.
/// Returns `0` for empty/reversed-bounds ranges (e.g. `5..2`, `5..=2`).
pub fn range_len(start: i128, end: i128, inclusive: bool) -> u128 {
    if inclusive {
        if end < start {
            return 0;
        }
        (end as u128).wrapping_sub(start as u128).saturating_add(1)
    } else {
        if end <= start {
            return 0;
        }
        (end as u128).wrapping_sub(start as u128)
    }
}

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
                    let span = range_len(start, end, inc);
                    if span == 0 {
                        let sep = if inc { "..=" } else { ".." };
                        return Err(format!("cannot sample from empty range {start}{sep}{end}"));
                    }
                    if inc && start == i128::MIN && end == i128::MAX {
                        let hi = session.rng.next_u64() as u128;
                        let lo = session.rng.next_u64() as u128;
                        return Ok(Value::Int(((hi << 64) | lo) as i128));
                    }
                    let r = sample_u128_below(span, session);
                    Ok(Value::Int((start as u128).wrapping_add(r) as i128))
                }
                "Domain" => {
                    let kind = m.get("kind").and_then(|v| v.as_str().ok()).unwrap_or("");
                    if kind == "Bool" {
                        return Ok(Value::Bool(session.rng.r#gen::<bool>()));
                    }
                    if kind == "Byte" {
                        return Ok(Value::Byte(session.rng.r#gen::<u8>()));
                    }
                    if let Some(mod_v) = m.get("modulus") {
                        let p = value_to_bigint(mod_v)?;
                        if p <= BigInt::zero() {
                            return Err(format!(
                                "cannot sample from {kind}: modulus must be positive, got {p}"
                            ));
                        }
                        return Ok(crate::stdlib::bigint_to_value(sample_bigint_below(
                            &p, session,
                        )));
                    }
                    // Unbounded/abstract domains have no uniform distribution;
                    // do not fabricate a 64-bit Int as a stand-in for Elem/Nat/Int.
                    return Err(format!(
                        "cannot sample from unsupported domain `{kind}`: unbounded or abstract domain has no finite uniform distribution (use Z(q), Bits(n), a finite range, or Set(...))"
                    ));
                }
                "BitsDomain" => {
                    let width = m
                        .get("width")
                        .ok_or("BitsDomain missing width")?
                        .as_i128()?;
                    let (bits, nbytes) = checked_bits_width(width)?;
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
                    let len_raw = m.get("len").ok_or("ArrayDomain missing len")?.as_i128()?;
                    let len = checked_domain_len(len_raw, "ArrayDomain")?;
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
                    let k_raw = match m.get("count") {
                        Some(v) => v.as_i128()?,
                        None => 4,
                    };
                    let k = checked_domain_len(k_raw, "SetDomain")?;
                    let max_attempts = k
                        .checked_mul(16)
                        .and_then(|v| v.checked_add(32))
                        .ok_or("SetDomain attempt budget overflow")?;
                    let mut out = Vec::with_capacity(k);
                    let mut seen = BTreeSet::new();
                    let mut attempts = 0usize;
                    while out.len() < k && attempts < max_attempts {
                        session.tick().map_err(|e| e.into_error_string())?;
                        attempts += 1;
                        let candidate = sample_from_value(&elem, session)?;
                        if seen.insert(value_key_string(&candidate)) {
                            out.push(candidate);
                        }
                    }
                    Ok(Value::Set(out))
                }
                "GFField" => {
                    let deg_i = m.get("deg").ok_or("GFField missing deg")?.as_i128()?;
                    if !(1..=64).contains(&deg_i) {
                        return Err(format!(
                            "GFField deg out of range: {deg_i} (must be in 1..=64)"
                        ));
                    }
                    let deg = deg_i as u8;
                    let poly = m.get("poly").ok_or("GFField missing poly")?.as_i128()? as u64;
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
                            let p_v = m.get("p").ok_or("bernoulli dist missing p")?;
                            let p = validate_prob(value_to_f64(p_v)?, "bernoulli(p)")?;
                            Ok(Value::Bool(session.rng.r#gen::<f64>() < p))
                        }
                        "binomial" => {
                            let n_raw = m.get("n").ok_or("binomial dist missing n")?.as_i128()?;
                            let p = validate_prob(
                                value_to_f64(m.get("p").ok_or("binomial dist missing p")?)?,
                                "binomial(n, p)",
                            )?;
                            Ok(Value::Int(sample_binomial(n_raw, p, session)?))
                        }
                        "geometric" => {
                            let p = value_to_f64(m.get("p").ok_or("geometric dist missing p")?)?;
                            Ok(Value::Int(sample_geometric(p, session)?))
                        }
                        "discrete" => {
                            let w_val = m.get("weights").ok_or("discrete dist missing weights")?;
                            Ok(Value::Int(sample_discrete_weights(w_val, session)?))
                        }
                        "cbd" => {
                            let eta_i = m.get("eta").ok_or("cbd dist missing eta")?.as_i128()?;
                            if !(0..=10_000).contains(&eta_i) {
                                return Err(format!("cbd(eta) requires 0 <= eta <= 10000, got {eta_i}"));
                            }
                            Ok(Value::Int(sample_cbd(eta_i as usize, session)))
                        }
                        "discrete_gauss" => {
                            let s_v = m.get("sigma").ok_or("discrete_gauss dist missing sigma")?;
                            let sigma = value_to_f64(s_v)?;
                            if !sigma.is_finite() || sigma <= 0.0 {
                                return Err(format!("discrete_gauss(sigma) requires sigma > 0, got {sigma}"));
                            }
                            Ok(sample_discrete_gauss(sigma, session))
                        }
                        "laplace" => {
                            let b_v = m.get("b").ok_or("laplace dist missing b")?;
                            let b = value_to_f64(b_v)?;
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
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => {
            if *step == 0 {
                return Err("cannot sample uniformly from empty range".to_string());
            }
            let len = Value::range_len(*start, *end, *inclusive, *step);
            if len == 0 {
                return Err("cannot sample uniformly from empty range".to_string());
            }
            if *inclusive && *step == 1 && *start == i128::MIN && *end == i128::MAX {
                let hi = session.rng.next_u64() as u128;
                let lo = session.rng.next_u64() as u128;
                return Ok(Value::Int(((hi << 64) | lo) as i128));
            }
            let idx = sample_u128_below(len, session);
            let offset = idx
                .checked_mul(step.unsigned_abs())
                .ok_or_else(|| "range sample offset overflow".to_string())?;
            let val = if *step > 0 {
                (*start as u128).wrapping_add(offset) as i128
            } else {
                let top = if *inclusive { *end } else { end.checked_sub(1).ok_or("range sample underflow")? };
                (top as u128).wrapping_sub(offset) as i128
            };
            Ok(Value::Int(val))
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

/// Unbiased uniform `u32` in `[0, bound)` using rejection sampling.
pub(crate) fn sample_u32_below(bound: u32, session: &mut EvalSession) -> u32 {
    if bound <= 1 {
        return 0;
    }
    let limit = u32::MAX - (u32::MAX % bound);
    loop {
        let v = session.rng.next_u32();
        if v < limit {
            return v % bound;
        }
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

fn validate_prob(p: f64, ctx: &str) -> Result<f64, String> {
    if !p.is_finite() || !(0.0..=1.0).contains(&p) {
        return Err(format!("{ctx} requires 0 <= p <= 1, got {p}"));
    }
    Ok(p)
}

fn sample_binomial(n_raw: i128, p: f64, session: &mut EvalSession) -> Result<i128, String> {
    if n_raw < 0 || n_raw > MAX_RANGE_MATERIALIZE as i128 {
        return Err(format!(
            "binomial(n, p) requires 0 <= n <= {MAX_RANGE_MATERIALIZE}, got {n_raw}"
        ));
    }
    let p = validate_prob(p, "binomial(n, p)")?;
    let mut successes = 0i128;
    for _ in 0..(n_raw as usize) {
        session.tick().map_err(|e| e.into_error_string())?;
        if session.rng.r#gen::<f64>() < p {
            successes += 1;
        }
    }
    Ok(successes)
}

fn sample_geometric(p: f64, session: &mut EvalSession) -> Result<i128, String> {
    if !p.is_finite() || p <= 0.0 || p > 1.0 {
        return Err(format!("geometric(p) requires 0 < p <= 1, got {p}"));
    }
    if p == 1.0 {
        return Ok(1);
    }
    let u: f64 = (1.0 - session.rng.r#gen::<f64>()).max(f64::MIN_POSITIVE);
    let k = (u.ln() / (-p).ln_1p()).floor() + 1.0;
    Ok(k.max(1.0) as i128)
}

fn sample_discrete_weights(weights_val: &Value, session: &mut EvalSession) -> Result<i128, String> {
    let items = match weights_val {
        Value::List(xs) | Value::Tuple(xs) => xs,
        other => {
            return Err(format!(
                "discrete(weights) expects a List/Tuple of weights, got {}",
                other.type_name()
            ));
        }
    };
    if items.is_empty() {
        return Err("discrete(weights) requires at least one weight".to_string());
    }
    let mut weights = Vec::with_capacity(items.len());
    let mut total = 0.0f64;
    for (i, item) in items.iter().enumerate() {
        let w = value_to_f64(item)?;
        if !w.is_finite() || w < 0.0 {
            return Err(format!(
                "discrete(weights) weight[{i}] must be finite and non-negative, got {w}"
            ));
        }
        weights.push(w);
        total += w;
    }
    if !total.is_finite() || total <= 0.0 {
        return Err("discrete(weights) requires strictly positive finite total weight".to_string());
    }
    let mut target = session.rng.r#gen::<f64>() * total;
    for (i, w) in weights.iter().enumerate() {
        if *w > 0.0 {
            if target < *w {
                return Ok(i as i128);
            }
            target -= *w;
        }
    }
    let last_pos = weights.iter().rposition(|&w| w > 0.0).unwrap_or(0);
    Ok(last_pos as i128)
}

fn sample_discrete_gauss(sigma: f64, session: &mut EvalSession) -> Value {
    // Exact discrete Gaussian D_{Z, sigma}(x) proportional to exp(-x^2 / (2 * sigma^2)).
    let sample = proofoven_lattice::sample_discrete_gaussian_z(
        0.0,
        sigma,
        &mut || session.rng.next_u64(),
    );
    crate::stdlib::bigint_to_value(sample)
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
    let count = range_len(start, end, inc);
    if count > MAX_RANGE_MATERIALIZE as u128 {
        return Err(format!(
            "range length {count} exceeds materialization limit ({MAX_RANGE_MATERIALIZE})"
        ));
    }
    let count_usize = count as usize;
    let mut out = Vec::with_capacity(count_usize);
    if count_usize == 0 {
        return Ok(out);
    }
    if !rev {
        let mut cur = start;
        for _ in 0..count_usize {
            out.push(Value::Int(cur));
            if let Some(next) = cur.checked_add(1) {
                cur = next;
            } else {
                break;
            }
        }
    } else {
        let mut cur = if inc {
            end
        } else {
            end.checked_sub(1).ok_or("range underflow")?
        };
        for _ in 0..count_usize {
            out.push(Value::Int(cur));
            if let Some(prev) = cur.checked_sub(1) {
                cur = prev;
            } else {
                break;
            }
        }
    }
    Ok(out)
}

fn display_sample_key(v: &Value) -> String {
    match v {
        Value::Str(s) => s.clone(),
        other => other.to_display_string(),
    }
}

fn empirical_probs(v: &Value, use_display_keys: bool) -> Result<BTreeMap<String, f64>, String> {
    match v {
        Value::Map(m) => {
            let mut out = BTreeMap::new();
            let mut sum = 0.0f64;
            for (k, val) in m {
                if k.starts_with("__") {
                    continue;
                }
                let p = value_to_f64(val)?;
                if !p.is_finite() || p < 0.0 {
                    return Err(format!(
                        "distribution probability/weight for `{k}` must be finite and non-negative, got {p}"
                    ));
                }
                out.insert(k.clone(), p);
                sum += p;
            }
            if out.is_empty() {
                return Err("distribution probability map must not be empty".to_string());
            }
            if !sum.is_finite() || sum <= 0.0 {
                return Err(
                    "distribution probabilities/weights must have strictly positive finite sum"
                        .to_string(),
                );
            }
            if (sum - 1.0).abs() > 1e-6 {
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
                let k = if use_display_keys {
                    display_sample_key(x)
                } else {
                    value_key_string(x)
                };
                *counts.entry(k).or_insert(0) += 1;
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

/// Concrete confidence interval attached to `Pr[...]` and `tvd(...)` results.
#[derive(Debug, Clone, PartialEq)]
pub struct StatisticalInterval {
    pub kind: String,
    pub estimate: f64,
    pub lower: f64,
    pub upper: f64,
    pub confidence: f64,
    pub trials: usize,
    pub sufficient: bool,
    pub exact: bool,
}

/// Build a marker map value carrying a statistical interval for assertions/printing.
pub fn make_statistical_value(
    kind: &str,
    estimate: f64,
    lower: f64,
    upper: f64,
    confidence: f64,
    trials: usize,
    sufficient: bool,
    exact: bool,
    method: &str,
    message: &str,
) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__stat".to_string(), Value::Str("StatisticalEstimate".to_string()));
    m.insert("kind".to_string(), Value::Str(kind.to_string()));
    m.insert("estimate".to_string(), Value::Float(estimate));
    m.insert("lower".to_string(), Value::Float(lower));
    m.insert("upper".to_string(), Value::Float(upper));
    m.insert("confidence".to_string(), Value::Float(confidence));
    m.insert("trials".to_string(), Value::Int(trials as i128));
    m.insert("sufficient".to_string(), Value::Bool(sufficient));
    m.insert("exact".to_string(), Value::Bool(exact));
    m.insert("method".to_string(), Value::Str(method.to_string()));
    m.insert("message".to_string(), Value::Str(message.to_string()));
    Value::Map(m)
}

/// Extract the interval carried by a statistical marker map, if any.
pub fn statistical_interval(v: &Value) -> Option<StatisticalInterval> {
    let Value::Map(m) = v else {
        return None;
    };
    if !matches!(m.get("__stat"), Some(Value::Str(t)) if t == "StatisticalEstimate") {
        return None;
    }
    let num = |k: &str| -> Option<f64> {
        match m.get(k)? {
            Value::Float(x) => Some(*x),
            Value::Int(n) => Some(*n as f64),
            _ => None,
        }
    };
    Some(StatisticalInterval {
        kind: m
            .get("kind")
            .and_then(|v| v.as_str().ok())
            .unwrap_or("statistical")
            .to_string(),
        estimate: num("estimate")?,
        lower: num("lower")?,
        upper: num("upper")?,
        confidence: num("confidence").unwrap_or(0.95),
        trials: m
            .get("trials")
            .and_then(|v| v.as_i128().ok())
            .unwrap_or(0) as usize,
        sufficient: m
            .get("sufficient")
            .and_then(|v| v.as_bool().ok())
            .unwrap_or(true),
        exact: m
            .get("exact")
            .and_then(|v| v.as_bool().ok())
            .unwrap_or(false),
    })
}

/// Wilson score interval for a binomial proportion at `confidence` (default 95%).
pub fn wilson_interval(successes: usize, trials: usize, confidence: f64) -> (f64, f64) {
    if trials == 0 || !confidence.is_finite() {
        return (0.0, 1.0);
    }
    // Normal quantile z for common confidence levels via Acklam approximation.
    let alpha = (1.0 - confidence).clamp(1e-12, 1.0 - 1e-12);
    let z = normal_quantile(1.0 - alpha / 2.0);
    let n = trials as f64;
    let p = (successes as f64 / n).clamp(0.0, 1.0);
    let denom = 1.0 + z * z / n;
    let center = (p + z * z / (2.0 * n)) / denom;
    let half = z * ((p * (1.0 - p) / n + z * z / (4.0 * n * n)).max(0.0)).sqrt() / denom;
    let mut lo = (center - half).max(0.0);
    let mut hi = (center + half).min(1.0);
    if successes == 0 {
        lo = 0.0;
    }
    if successes >= trials {
        hi = 1.0;
    }
    (lo.min(p), hi.max(p))
}

/// Inverse standard normal CDF approximation (Acklam), accurate to ~1e-9.
pub fn normal_quantile(q: f64) -> f64 {
    let q = q.clamp(1e-12, 1.0 - 1e-12);
    let a = [
        -3.969683028665376e+01,
        2.209460984245205e+02,
        -2.759285104469687e+02,
        1.383577518672690e+02,
        -3.066479806614716e+01,
        2.506628277459239e+00,
    ];
    let b = [
        -5.447609879822406e+01,
        1.615858368580409e+02,
        -1.556989798598866e+02,
        6.680131188771972e+01,
        -1.328068155288572e+01,
    ];
    let c = [
        -7.784894002430293e-03,
        -3.223964580411365e-01,
        -2.400758277161838e+00,
        -2.549732539343734e+00,
        4.374664141464968e+00,
        2.938163982698783e+00,
    ];
    let d = [
        7.784695709041462e-03,
        3.224671290700398e-01,
        2.445134137142996e+00,
        3.754408661907416e+00,
    ];
    let plow = 0.02425;
    let phigh = 1.0 - plow;
    if q < plow {
        let r = (-2.0 * q.ln()).sqrt();
        (((((c[0] * r + c[1]) * r + c[2]) * r + c[3]) * r + c[4]) * r + c[5])
            / ((((d[0] * r + d[1]) * r + d[2]) * r + d[3]) * r + 1.0)
    } else if q <= phigh {
        let r = q - 0.5;
        let rr = r * r;
        (((((a[0] * rr + a[1]) * rr + a[2]) * rr + a[3]) * rr + a[4]) * rr + a[5]) * r
            / (((((b[0] * rr + b[1]) * rr + b[2]) * rr + b[3]) * rr + b[4]) * rr + 1.0)
    } else {
        let r = (-2.0 * (1.0 - q).ln()).sqrt();
        -(((((c[0] * r + c[1]) * r + c[2]) * r + c[3]) * r + c[4]) * r + c[5])
            / ((((d[0] * r + d[1]) * r + d[2]) * r + d[3]) * r + 1.0)
    }
}

fn as_sample_slice(v: &Value) -> Option<&[Value]> {
    match v {
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => Some(xs.as_slice()),
        _ => None,
    }
}

/// Non-parametric bootstrap confidence interval for the TV distance between two
/// independent sample distributions (deterministic local PRNG seeded from sample content).
fn bootstrap_tvd_interval(s1: &[Value], s2: &[Value], estimate: f64, confidence: f64) -> (f64, f64) {
    // Deterministic seed from lengths + first/last sample key strings; local RNG avoids
    // perturbing the evaluator/session RNG stream.
    let mut seed = 0x9E37_79B9_7F4A_7C15u64
        ^ (s1.len() as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9)
        ^ ((s2.len() as u64).rotate_left(17));
    for v in s1.iter().take(8).chain(s2.iter().take(8)) {
        for b in value_key_string(v).bytes() {
            seed = seed.wrapping_mul(1099511628211).wrapping_add(b as u64);
        }
    }
    // xorshift64* inlined to avoid coupling to session RNG.
    let mut rng_state = seed | 1;
    let mut next = || {
        rng_state ^= rng_state >> 12;
        rng_state ^= rng_state << 25;
        rng_state ^= rng_state >> 27;
        rng_state.wrapping_mul(0x2545_F491_4F6C_DD1D)
    };
    let resamples = 256usize;
    let mut vals = Vec::with_capacity(resamples);
    for _ in 0..resamples {
        let mut c1: BTreeMap<String, usize> = BTreeMap::new();
        let mut c2: BTreeMap<String, usize> = BTreeMap::new();
        for _ in 0..s1.len() {
            let i = (next() as usize) % s1.len();
            *c1.entry(value_key_string(&s1[i])).or_insert(0) += 1;
        }
        for _ in 0..s2.len() {
            let i = (next() as usize) % s2.len();
            *c2.entry(value_key_string(&s2[i])).or_insert(0) += 1;
        }
        let mut keys: Vec<String> = c1.keys().chain(c2.keys()).cloned().collect();
        keys.sort();
        keys.dedup();
        let n1 = s1.len() as f64;
        let n2 = s2.len() as f64;
        let sum: f64 = keys
            .iter()
            .map(|k| {
                let p1 = *c1.get(k).unwrap_or(&0) as f64 / n1;
                let p2 = *c2.get(k).unwrap_or(&0) as f64 / n2;
                (p1 - p2).abs()
            })
            .sum();
        vals.push(0.5 * sum);
    }
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let alpha = (1.0 - confidence).clamp(1e-6, 1.0 - 1e-6);
    let lo_idx = (((alpha / 2.0) * (resamples as f64 - 1.0)).floor() as usize).min(resamples - 1);
    let hi_idx = (((1.0 - alpha / 2.0) * (resamples as f64 - 1.0)).ceil() as usize).min(resamples - 1);
    let lower = vals[lo_idx].min(estimate);
    let upper = vals[hi_idx].max(estimate);
    (lower.max(0.0), upper.min(1.0))
}

pub fn call(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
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
            let p = validate_prob(
                value_to_f64(pos_args.first().ok_or("bernoulli(p) expects 1 arg")?)?,
                "bernoulli(p)",
            )?;
            Ok(Value::Bool(session.rng.r#gen::<f64>() < p))
        })(),
        "binomial" => (|| {
            if pos_args.len() != 2 {
                return Err("binomial(n, p) expects 2 arguments".to_string());
            }
            let n = pos_args[0].as_i128()?;
            let p = value_to_f64(&pos_args[1])?;
            Ok(Value::Int(sample_binomial(n, p, session)?))
        })(),
        "geometric" => (|| {
            let p = value_to_f64(pos_args.first().ok_or("geometric(p) expects 1 arg")?)?;
            Ok(Value::Int(sample_geometric(p, session)?))
        })(),
        "discrete" => (|| {
            let w = pos_args
                .first()
                .ok_or("discrete(weights) expects 1 arg")?;
            Ok(Value::Int(sample_discrete_weights(w, session)?))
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
            Ok(sample_discrete_gauss(sigma, session))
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
            let k_raw = pos_args[1].as_i128()?;
            if k_raw < 0 {
                return Err(format!("choose: k must be non-negative, got {k_raw}"));
            }
            let k = usize::try_from(k_raw)
                .map_err(|_| format!("choose: k={k_raw} out of range"))?;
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
                return Err("tvd(d1, d2, [confidence=0.95]) expects 2 arguments".to_string());
            }
            let mut confidence = 0.95_f64;
            for (k, v) in named_args {
                let kn = k.to_ascii_lowercase();
                match kn.as_str() {
                    "confidence" => {
                        let c = value_to_f64(v)?;
                        if !(0.0 < c && c < 1.0) {
                            return Err(format!("tvd confidence must be in (0,1), got {c}"));
                        }
                        confidence = c;
                    }
                    "alpha" => {
                        let a = value_to_f64(v)?;
                        if !(0.0 < a && a < 1.0) {
                            return Err(format!("tvd alpha must be in (0,1), got {a}"));
                        }
                        confidence = 1.0 - a;
                    }
                    other => {
                        return Err(format!(
                            "unknown named argument `{other}` for tvd (supported: confidence, alpha)"
                        ));
                    }
                }
            }
            let s1_opt = as_sample_slice(&pos_args[0]);
            let s2_opt = as_sample_slice(&pos_args[1]);
            let use_display_keys = s1_opt.is_none() || s2_opt.is_none();
            let p1 = empirical_probs(&pos_args[0], use_display_keys)?;
            let p2 = empirical_probs(&pos_args[1], use_display_keys)?;
            let mut keys: Vec<String> = p1.keys().chain(p2.keys()).cloned().collect();
            keys.sort();
            keys.dedup();
            let sum_abs: f64 = keys
                .iter()
                .map(|k| (p1.get(k).copied().unwrap_or(0.0) - p2.get(k).copied().unwrap_or(0.0)).abs())
                .sum();
            let estimate = 0.5 * sum_abs;
            // Probability maps are exact distributions -> exact TV distance.
            if let (Some(s1), Some(s2)) = (s1_opt, s2_opt) {
                let (n1, n2) = (s1.len(), s2.len());
                let (lower, upper) = bootstrap_tvd_interval(s1, s2, estimate, confidence);
                let max_ci_width = (1.0 - confidence).max(0.10);
                let sufficient = n1 >= 30 && n2 >= 30 && (upper - lower) <= max_ci_width;
                let msg = format!(
                    "bootstrap {:.0}% CI for TVD from n1={n1}, n2={n2} samples [{lower:.4}, {upper:.4}]",
                    confidence * 100.0
                );
                return Ok(make_statistical_value(
                    "tvd",
                    estimate,
                    lower,
                    upper,
                    confidence,
                    n1 + n2,
                    sufficient,
                    false,
                    "nonparametric bootstrap (256 resamples)",
                    &msg,
                ));
            }
            Ok(Value::Float(estimate))
        })(),
        "shannon_entropy" | "entropy" => (|| {
            let p = empirical_probs(pos_args.first().ok_or("entropy expects 1 arg")?, false)?;
            let h: f64 = p
                .values()
                .filter(|x| **x > 0.0)
                .map(|x| -x * x.log2())
                .sum();
            Ok(Value::Float(h))
        })(),
        "min_entropy" => (|| {
            let p = empirical_probs(pos_args.first().ok_or("min_entropy expects 1 arg")?, false)?;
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

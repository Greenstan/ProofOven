use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, default_field_prime, value_to_bigint, value_to_f64};
use crate::value::Value;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub fn egcd_big(a: &BigInt, b: &BigInt) -> (BigInt, BigInt, BigInt) {
    if b.is_zero() {
        if a.is_negative() {
            return (-a, -BigInt::one(), BigInt::zero());
        }
        return (a.clone(), BigInt::one(), BigInt::zero());
    }
    let (mut old_r, mut r) = (a.clone(), b.clone());
    let (mut old_s, mut s) = (BigInt::one(), BigInt::zero());
    let (mut old_t, mut t) = (BigInt::zero(), BigInt::one());
    while !r.is_zero() {
        let q = old_r.div_floor(&r);
        let nr = old_r - &q * &r;
        old_r = r;
        r = nr;
        let ns = old_s - &q * &s;
        old_s = s;
        s = ns;
        let nt = old_t - &q * &t;
        old_t = t;
        t = nt;
    }
    if old_r.is_negative() {
        (-old_r, -old_s, -old_t)
    } else {
        (old_r, old_s, old_t)
    }
}

pub fn mod_norm(x: &BigInt, m: &BigInt) -> BigInt {
    let r = x % m;
    if r.is_negative() {
        r + m
    } else {
        r
    }
}

pub fn mod_inv_big(a: &BigInt, m: &BigInt) -> Result<BigInt, String> {
    if m.is_zero() || m.is_negative() {
        return Err("mod_inv modulus must be positive".to_string());
    }
    let (g, x, _) = egcd_big(&mod_norm(a, m), m);
    if !g.is_one() {
        return Err(format!("modular inverse does not exist for gcd={g}"));
    }
    Ok(mod_norm(&x, m))
}

pub fn mod_pow_big(base: &BigInt, exp: &BigInt, m: &BigInt) -> Result<BigInt, String> {
    if m.is_zero() || m.is_negative() {
        return Err("mod_pow modulus must be positive".to_string());
    }
    if m.is_one() {
        return Ok(BigInt::zero());
    }
    if exp.is_negative() {
        let inv = mod_inv_big(base, m)?;
        return Ok(inv.modpow(&(-exp), m));
    }
    Ok(mod_norm(base, m).modpow(exp, m))
}

pub fn crt_big(pairs: &[(BigInt, BigInt)]) -> Result<BigInt, String> {
    if pairs.is_empty() {
        return Err("crt requires at least one congruence".to_string());
    }
    let mut x = BigInt::zero();
    let mut m_acc = BigInt::one();
    for (r, m) in pairs {
        if m.is_zero() || m.is_negative() {
            return Err("crt modulus must be positive".to_string());
        }
        let r_norm = mod_norm(r, m);
        let (g, s, _) = egcd_big(&m_acc, m);
        let diff = &r_norm - &x;
        if (&diff % &g) != BigInt::zero() {
            return Err("crt system has no solution (incompatible moduli)".to_string());
        }
        let step = (&diff / &g) * s;
        let m_div_g = m / &g;
        let k = mod_norm(&step, &m_div_g);
        x += &m_acc * k;
        m_acc *= m_div_g;
        x = mod_norm(&x, &m_acc);
    }
    Ok(x)
}

/// Deterministic Miller-Rabin for all u64 (and strong probable prime test with 12 fixed bases for larger BigInts).
pub fn is_prime_big(n: &BigInt) -> bool {
    let two = BigInt::from(2);
    if n < &two {
        return false;
    }
    let small_primes: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for p in small_primes {
        let bp = BigInt::from(p);
        if n == &bp {
            return true;
        }
        if (n % &bp).is_zero() {
            return false;
        }
    }
    let n_minus_1: BigInt = n - BigInt::one();
    let mut d = n_minus_1.clone();
    let mut s = 0usize;
    while d.is_even() {
        d >>= 1;
        s += 1;
    }
    for a in small_primes {
        let ba = BigInt::from(a);
        if ba >= *n {
            break;
        }
        let mut x = ba.modpow(&d, n);
        if x.is_one() || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 0..(s - 1) {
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

pub fn gf_mul_u8(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    p
}

pub fn transpose_value(v: &Value) -> Result<Value, String> {
    let rows = match v {
        Value::List(rs) => rs,
        other => return Err(format!("transpose expects Matrix (List of Lists), got {}", other.type_name())),
    };
    if rows.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    let row_vecs: Vec<&Vec<Value>> = rows
        .iter()
        .map(|r| match r {
            Value::List(xs) => Ok(xs),
            other => Err(format!("transpose row must be List, got {}", other.type_name())),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let cols = row_vecs[0].len();
    for rv in &row_vecs {
        if rv.len() != cols {
            return Err("transpose requires rectangular matrix".to_string());
        }
    }
    let mut out = Vec::with_capacity(cols);
    for c in 0..cols {
        let mut col_vec = Vec::with_capacity(row_vecs.len());
        for rv in &row_vecs {
            col_vec.push(rv[c].clone());
        }
        out.push(Value::List(col_vec));
    }
    Ok(Value::List(out))
}

fn read_matrix_big(v: &Value) -> Result<Vec<Vec<BigInt>>, String> {
    let rows = match v {
        Value::List(rs) => rs,
        other => return Err(format!("expected matrix, got {}", other.type_name())),
    };
    let mut out = Vec::with_capacity(rows.len());
    for r in rows {
        match r {
            Value::List(xs) => {
                let mut row = Vec::with_capacity(xs.len());
                for x in xs {
                    row.push(value_to_bigint(x)?);
                }
                out.push(row);
            }
            other => return Err(format!("matrix row must be List, got {}", other.type_name())),
        }
    }
    Ok(out)
}

fn matrix_big_to_value(m: Vec<Vec<BigInt>>) -> Value {
    Value::List(
        m.into_iter()
            .map(|r| Value::List(r.into_iter().map(bigint_to_value).collect()))
            .collect(),
    )
}

fn mat_mul_big(
    a: &[Vec<BigInt>],
    b: &[Vec<BigInt>],
    modulus: Option<&BigInt>,
) -> Result<Vec<Vec<BigInt>>, String> {
    let rows = a.len();
    if rows == 0 || b.is_empty() {
        return Ok(Vec::new());
    }
    let inner = a[0].len();
    if b.len() != inner {
        return Err(format!("mat_mul shape mismatch: {rows}x{inner} * {}x...", b.len()));
    }
    let cols = b[0].len();
    let mut out = vec![vec![BigInt::zero(); cols]; rows];
    for i in 0..rows {
        for k in 0..inner {
            for j in 0..cols {
                out[i][j] += &a[i][k] * &b[k][j];
                if let Some(p) = modulus {
                    out[i][j] = mod_norm(&out[i][j], p);
                }
            }
        }
    }
    Ok(out)
}

fn rref_mod(mut m: Vec<Vec<BigInt>>, p: &BigInt) -> Result<(Vec<Vec<BigInt>>, BigInt), String> {
    let rows = m.len();
    if rows == 0 {
        return Ok((m, BigInt::one()));
    }
    let cols = m[0].len();
    for r in 0..rows {
        for c in 0..cols {
            m[r][c] = mod_norm(&m[r][c], p);
        }
    }
    let mut det = BigInt::one();
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }
        let mut found = None;
        for r in pivot_row..rows {
            if !m[r][col].is_zero() {
                found = Some(r);
                break;
            }
        }
        let Some(pr) = found else {
            if col < rows {
                det = BigInt::zero();
            }
            continue;
        };
        if pr != pivot_row {
            m.swap(pr, pivot_row);
            det = mod_norm(&(-det), p);
        }
        let pv = m[pivot_row][col].clone();
        det = mod_norm(&(det * &pv), p);
        let pv_inv = mod_inv_big(&pv, p)?;
        for c in 0..cols {
            m[pivot_row][c] = mod_norm(&(&m[pivot_row][c] * &pv_inv), p);
        }
        for r in 0..rows {
            if r != pivot_row && !m[r][col].is_zero() {
                let factor = m[r][col].clone();
                for c in 0..cols {
                    let sub = &factor * &m[pivot_row][c];
                    m[r][c] = mod_norm(&(&m[r][c] - sub), p);
                }
            }
        }
        pivot_row += 1;
    }
    if pivot_row < rows {
        det = BigInt::zero();
    }
    Ok((m, det))
}

pub fn poly_eval_mod(coeffs: &[BigInt], x: &BigInt, p: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in coeffs.iter().rev() {
        acc = mod_norm(&(&acc * x + c), p);
    }
    acc
}

/// Returns the Lagrange interpolating polynomial coefficients (ascending degree) mod `p`.
pub fn lagrange_interp_coeffs(points: &[(BigInt, BigInt)], p: &BigInt) -> Result<Vec<BigInt>, String> {
    let k = points.len();
    if k == 0 {
        return Ok(vec![BigInt::zero()]);
    }
    let mut result = vec![BigInt::zero(); k];
    for i in 0..k {
        let (ref xi, ref yi) = points[i];
        let mut basis = vec![BigInt::one()];
        let mut denom = BigInt::one();
        for j in 0..k {
            if i == j {
                continue;
            }
            let xj = &points[j].0;
            let mut next = vec![BigInt::zero(); basis.len() + 1];
            for (d, coeff) in basis.iter().enumerate() {
                next[d] = mod_norm(&(&next[d] - coeff * xj), p);
                next[d + 1] = mod_norm(&(&next[d + 1] + coeff), p);
            }
            basis = next;
            denom = mod_norm(&(denom * (xi - xj)), p);
        }
        let scale = mod_norm(&(yi * mod_inv_big(&denom, p)?), p);
        for (d, coeff) in basis.iter().enumerate() {
            result[d] = mod_norm(&(&result[d] + coeff * &scale), p);
        }
    }
    Ok(result)
}

pub fn lagrange_interp_at(points: &[(BigInt, BigInt)], x: &BigInt, p: &BigInt) -> Result<BigInt, String> {
    let mut total = BigInt::zero();
    for i in 0..points.len() {
        let (ref xi, ref yi) = points[i];
        let mut num = BigInt::one();
        let mut den = BigInt::one();
        for j in 0..points.len() {
            if i == j {
                continue;
            }
            let xj = &points[j].0;
            num = mod_norm(&(num * (x - xj)), p);
            den = mod_norm(&(den * (xi - xj)), p);
        }
        let li = mod_norm(&(num * mod_inv_big(&den, p)?), p);
        total = mod_norm(&(total + yi * li), p);
    }
    Ok(total)
}

fn parse_points_arg(v: &Value) -> Result<Vec<(BigInt, BigInt)>, String> {
    let xs = match v {
        Value::List(xs) => xs,
        other => return Err(format!("lagrange_interp expects list of (x, y) pairs, got {}", other.type_name())),
    };
    let mut pts = Vec::with_capacity(xs.len());
    for item in xs {
        match item {
            Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                pts.push((value_to_bigint(&t[0])?, value_to_bigint(&t[1])?));
            }
            other => return Err(format!("expected (x, y) pair, got {}", other.to_display_string())),
        }
    }
    Ok(pts)
}

pub fn value_len(v: &Value) -> Result<usize, String> {
    match v {
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => Ok(xs.len()),
        Value::Bytes(bs) => Ok(bs.len()),
        Value::Str(s) => Ok(s.chars().count()),
        Value::Map(m) => Ok(m.keys().filter(|k| !k.starts_with("__")).count()),
        other => Err(format!("len() unsupported for {}", other.type_name())),
    }
}

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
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
        "sum" => (|| {
            let xs = match pos_args.first() {
                Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => xs,
                _ => return Err("sum(xs) expects iterable".to_string()),
            };
            if xs.iter().any(|x| matches!(x, Value::Float(_))) {
                let mut acc = 0.0f64;
                for x in xs {
                    acc += value_to_f64(x)?;
                }
                Ok(Value::Float(acc))
            } else {
                let mut acc = BigInt::zero();
                for x in xs {
                    acc += value_to_bigint(x)?;
                }
                Ok(bigint_to_value(acc))
            }
        })(),
        "prod" => (|| {
            let xs = match pos_args.first() {
                Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => xs,
                _ => return Err("prod(xs) expects iterable".to_string()),
            };
            if xs.iter().any(|x| matches!(x, Value::Float(_))) {
                let mut acc = 1.0f64;
                for x in xs {
                    acc *= value_to_f64(x)?;
                }
                Ok(Value::Float(acc))
            } else {
                let mut acc = BigInt::one();
                for x in xs {
                    acc *= value_to_bigint(x)?;
                }
                Ok(bigint_to_value(acc))
            }
        })(),
        "zip" => (|| {
            if pos_args.len() != 2 {
                return Err("zip(a, b) expects 2 arguments".to_string());
            }
            let a = match &pos_args[0] {
                Value::List(xs) | Value::Tuple(xs) => xs,
                _ => return Err("zip expects lists".to_string()),
            };
            let b = match &pos_args[1] {
                Value::List(xs) | Value::Tuple(xs) => xs,
                _ => return Err("zip expects lists".to_string()),
            };
            Ok(Value::List(
                a.iter()
                    .zip(b.iter())
                    .map(|(x, y)| Value::Tuple(vec![x.clone(), y.clone()]))
                    .collect(),
            ))
        })(),
        "len" => value_len(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("len expects 1 argument".to_string())),
        })
        .map(|n| Value::Int(n as i128)),
        "map" => (|| {
            if pos_args.len() != 2 {
                return Err("map(xs, f) expects 2 arguments".to_string());
            }
            let (list, func) = match (&pos_args[0], &pos_args[1]) {
                (Value::List(xs), f) if matches!(f, Value::Closure { .. } | Value::BuiltinFn(_)) => (xs, f),
                (f, Value::List(xs)) if matches!(f, Value::Closure { .. } | Value::BuiltinFn(_)) => (xs, f),
                _ => return Err("map expects a list and a callable".to_string()),
            };
            let mut out = Vec::with_capacity(list.len());
            for item in list {
                out.push(session.invoke_value(func, vec![item.clone()], Vec::new(), Vec::new())?);
            }
            Ok(Value::List(out))
        })(),
        "filter" => (|| {
            if pos_args.len() != 2 {
                return Err("filter(xs, f) expects 2 arguments".to_string());
            }
            let (list, func) = match (&pos_args[0], &pos_args[1]) {
                (Value::List(xs), f) if matches!(f, Value::Closure { .. } | Value::BuiltinFn(_)) => (xs, f),
                (f, Value::List(xs)) if matches!(f, Value::Closure { .. } | Value::BuiltinFn(_)) => (xs, f),
                _ => return Err("filter expects a list and a callable".to_string()),
            };
            let mut out = Vec::new();
            for item in list {
                if session
                    .invoke_value(func, vec![item.clone()], Vec::new(), Vec::new())?
                    .as_bool()?
                {
                    out.push(item.clone());
                }
            }
            Ok(Value::List(out))
        })(),
        "fold" => (|| {
            if pos_args.len() != 3 {
                return Err("fold(xs, init, f) expects 3 arguments".to_string());
            }
            let xs = match &pos_args[0] {
                Value::List(xs) => xs,
                _ => return Err("fold first arg must be a list".to_string()),
            };
            let mut acc = pos_args[1].clone();
            let func = &pos_args[2];
            for item in xs {
                acc = session.invoke_value(func, vec![acc, item.clone()], Vec::new(), Vec::new())?;
            }
            Ok(acc)
        })(),
        "range" => (|| match pos_args.len() {
            1 => {
                let end = pos_args[0].as_i128()?;
                Ok(Value::List((0..end).map(Value::Int).collect()))
            }
            2 => {
                let start = pos_args[0].as_i128()?;
                let end = pos_args[1].as_i128()?;
                Ok(Value::List((start..end).map(Value::Int).collect()))
            }
            3 => {
                let start = pos_args[0].as_i128()?;
                let end = pos_args[1].as_i128()?;
                let step = pos_args[2].as_i128()?;
                if step == 0 {
                    return Err("range step cannot be 0".to_string());
                }
                let mut out = Vec::new();
                let mut cur = start;
                if step > 0 {
                    while cur < end {
                        out.push(Value::Int(cur));
                        cur += step;
                    }
                } else {
                    while cur > end {
                        out.push(Value::Int(cur));
                        cur += step;
                    }
                }
                Ok(Value::List(out))
            }
            _ => Err("range expects 1..=3 arguments".to_string()),
        })(),
        "abs" => (|| {
            let v = pos_args.first().ok_or("abs expects 1 argument")?;
            match v {
                Value::Int(n) => Ok(Value::Int(n.abs())),
                Value::BigInt(b) => Ok(bigint_to_value(b.abs())),
                Value::Float(x) => Ok(Value::Float(x.abs())),
                other => Err(format!("abs unsupported for {}", other.type_name())),
            }
        })(),
        "min" => (|| {
            if pos_args.len() == 1 {
                if let Value::List(xs) = &pos_args[0] {
                    if xs.is_empty() {
                        return Err("min of empty list".to_string());
                    }
                    let mut best = xs[0].clone();
                    for x in &xs[1..] {
                        if value_to_f64(x)? < value_to_f64(&best)? {
                            best = x.clone();
                        }
                    }
                    return Ok(best);
                }
            }
            if pos_args.len() < 2 {
                return Err("min expects at least 2 args or a list".to_string());
            }
            let mut best = pos_args[0].clone();
            for x in &pos_args[1..] {
                if value_to_f64(x)? < value_to_f64(&best)? {
                    best = x.clone();
                }
            }
            Ok(best)
        })(),
        "max" => (|| {
            if pos_args.len() == 1 {
                if let Value::List(xs) = &pos_args[0] {
                    if xs.is_empty() {
                        return Err("max of empty list".to_string());
                    }
                    let mut best = xs[0].clone();
                    for x in &xs[1..] {
                        if value_to_f64(x)? > value_to_f64(&best)? {
                            best = x.clone();
                        }
                    }
                    return Ok(best);
                }
            }
            if pos_args.len() < 2 {
                return Err("max expects at least 2 args or a list".to_string());
            }
            let mut best = pos_args[0].clone();
            for x in &pos_args[1..] {
                if value_to_f64(x)? > value_to_f64(&best)? {
                    best = x.clone();
                }
            }
            Ok(best)
        })(),
        "gf_mul" => (|| {
            if pos_args.len() != 2 {
                return Err("gf_mul(a, b) expects 2 arguments".to_string());
            }
            let a = (pos_args[0].as_i128()?.rem_euclid(256)) as u8;
            let b = (pos_args[1].as_i128()?.rem_euclid(256)) as u8;
            Ok(Value::Int(gf_mul_u8(a, b) as i128))
        })(),
        "transpose" => transpose_value(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("transpose expects 1 argument".to_string())),
        }),
        "mat_mul" => (|| {
            if pos_args.len() < 2 {
                return Err("mat_mul(A, B, mod?) expects 2 or 3 arguments".to_string());
            }
            let a = read_matrix_big(&pos_args[0])?;
            let b = read_matrix_big(&pos_args[1])?;
            let p = if pos_args.len() >= 3 {
                Some(value_to_bigint(&pos_args[2])?)
            } else {
                None
            };
            Ok(matrix_big_to_value(mat_mul_big(&a, &b, p.as_ref())?))
        })(),
        "det" => (|| {
            let m = read_matrix_big(pos_args.first().ok_or("det(M, p) expects matrix")?)?;
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            let (_, d) = rref_mod(m, &p)?;
            Ok(bigint_to_value(d))
        })(),
        "rref" => (|| {
            let m = read_matrix_big(pos_args.first().ok_or("rref(M, p) expects matrix")?)?;
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            let (reduced, _) = rref_mod(m, &p)?;
            Ok(matrix_big_to_value(reduced))
        })(),
        "inv" => (|| {
            let m = read_matrix_big(pos_args.first().ok_or("inv(M, p) expects matrix")?)?;
            let n = m.len();
            if n == 0 || m.iter().any(|r| r.len() != n) {
                return Err("inv requires a non-empty square matrix".to_string());
            }
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            let mut aug = Vec::with_capacity(n);
            for i in 0..n {
                let mut row = m[i].clone();
                row.resize(2 * n, BigInt::zero());
                row[n + i] = BigInt::one();
                aug.push(row);
            }
            let (reduced, det) = rref_mod(aug, &p)?;
            if det.is_zero() {
                return Err("matrix is singular modulo p".to_string());
            }
            let inv_m = reduced
                .into_iter()
                .map(|r| r[n..2 * n].to_vec())
                .collect::<Vec<_>>();
            Ok(matrix_big_to_value(inv_m))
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
        "push" | "append" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(list, elem) expects 2 arguments"));
            }
            let mut xs = match &pos_args[0] {
                Value::List(xs) => xs.clone(),
                _ => return Err(format!("{name} expects a list")),
            };
            xs.push(pos_args[1].clone());
            Ok(Value::List(xs))
        })(),
        "reverse" => (|| {
            match pos_args.first() {
                Some(Value::List(xs)) => {
                    let mut out = xs.clone();
                    out.reverse();
                    Ok(Value::List(out))
                }
                Some(Value::Bytes(bs)) => {
                    let mut out = bs.clone();
                    out.reverse();
                    Ok(Value::Bytes(out))
                }
                Some(Value::Str(s)) => Ok(Value::Str(s.chars().rev().collect())),
                _ => Err("reverse expects list, bytes, or string".to_string()),
            }
        })(),
        "sort" => (|| {
            let mut xs = match pos_args.first() {
                Some(Value::List(xs)) => xs.clone(),
                _ => return Err("sort expects a list".to_string()),
            };
            xs.sort_by(|a, b| {
                match (a, b) {
                    (Value::Int(x), Value::Int(y)) => x.cmp(y),
                    (Value::Str(x), Value::Str(y)) => x.cmp(y),
                    _ => {
                        let fx = value_to_f64(a).unwrap_or(0.0);
                        let fy = value_to_f64(b).unwrap_or(0.0);
                        fx.partial_cmp(&fy).unwrap_or(std::cmp::Ordering::Equal)
                    }
                }
            });
            Ok(Value::List(xs))
        })(),
        "keys" => (|| match pos_args.first() {
            Some(Value::Map(m)) => Ok(Value::List(
                m.keys()
                    .filter(|k| !k.starts_with("__"))
                    .cloned()
                    .map(Value::Str)
                    .collect(),
            )),
            _ => Err("keys expects a map".to_string()),
        })(),
        "values" => (|| match pos_args.first() {
            Some(Value::Map(m)) => Ok(Value::List(
                m.iter()
                    .filter(|(k, _)| !k.starts_with("__"))
                    .map(|(_, v)| v.clone())
                    .collect(),
            )),
            _ => Err("values expects a map".to_string()),
        })(),
        "str" => Ok(Value::Str(match pos_args.first() {
            Some(Value::Str(s)) => s.clone(),
            Some(v) => v.to_display_string(),
            None => String::new(),
        })),
        "int" => (|| match pos_args.first() {
            Some(v) => match v {
                Value::Float(x) => Ok(Value::Int(*x as i128)),
                Value::Str(s) => Ok(bigint_to_value(crate::stdlib::parse_raw_bigint(s.trim())?)),
                _ => Ok(bigint_to_value(value_to_bigint(v)?)),
            },
            None => Err("int expects 1 argument".to_string()),
        })(),
        "float" => (|| match pos_args.first() {
            Some(v) => Ok(Value::Float(value_to_f64(v)?)),
            None => Err("float expects 1 argument".to_string()),
        })(),
        "bytes" => (|| match pos_args.first() {
            Some(v) => Ok(Value::Bytes(v.as_bytes()?)),
            None => Err("bytes expects 1 argument".to_string()),
        })(),
        "set" => (|| match pos_args.first() {
            Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => {
                Ok(Value::Set(crate::stdlib::set_dedup(xs.clone())))
            }
            None => Ok(Value::Set(Vec::new())),
            _ => Err("set expects an iterable".to_string()),
        })(),
        "list" => (|| match pos_args.first() {
            Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => Ok(Value::List(xs.clone())),
            Some(Value::Bytes(bs)) => Ok(Value::List(bs.iter().map(|b| Value::Int(*b as i128)).collect())),
            Some(Value::Str(s)) => Ok(Value::List(s.chars().map(|c| Value::Str(c.to_string())).collect())),
            None => Ok(Value::List(Vec::new())),
            _ => Err("list expects an iterable".to_string()),
        })(),
        _ => return None,
    };
    let _ = BigInt::from(0).to_usize();
    Some(res)
}

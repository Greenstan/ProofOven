use crate::eval::EvalSession;
use crate::stdlib::{
    bigint_to_be_bytes_fixed, bigint_to_value, default_field_prime, dist, value_to_bigint,
    value_to_f64,
};
use crate::value::Value;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_syntax::TypeExpr;
use std::collections::BTreeMap;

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

/// Ensure a modular-arithmetic modulus is strictly positive (`p > 0`).
#[inline]
fn require_positive_modulus(p: &BigInt) -> Result<(), String> {
    if !p.is_positive() {
        return Err("modulus must be positive (> 0)".to_string());
    }
    Ok(())
}

/// Exact Jacobi symbol `(a / n)` for arbitrary signed `a` and positive odd `n`.
fn jacobi_symbol(a: &BigInt, n: &BigInt) -> i8 {
    if n.is_one() {
        return 1;
    }
    let mut a = mod_norm(a, n);
    let mut n = n.clone();
    let mut result: i8 = 1;
    while !a.is_zero() {
        if let Some(tz) = a.trailing_zeros() {
            if tz > 0 {
                a >>= tz;
                if tz & 1 == 1 {
                    let n_mod_8 = n.to_u32_digits().1.first().copied().unwrap_or(0) & 7;
                    if n_mod_8 == 3 || n_mod_8 == 5 {
                        result = -result;
                    }
                }
            }
        }
        let a_mod_4 = a.to_u32_digits().1.first().copied().unwrap_or(0) & 3;
        let n_mod_4 = n.to_u32_digits().1.first().copied().unwrap_or(0) & 3;
        if a_mod_4 == 3 && n_mod_4 == 3 {
            result = -result;
        }
        let rem = n % &a;
        n = a;
        a = rem;
    }
    if n.is_one() {
        result
    } else {
        0
    }
}

#[inline]
fn div2_mod_odd(x: BigInt, n: &BigInt) -> BigInt {
    let r = mod_norm(&x, n);
    if r.is_odd() {
        (r + n) >> 1
    } else {
        r >> 1
    }
}

/// Baillie-PSW primality test:
/// 1. Trial division by small primes up to 97,
/// 2. Strong Miller-Rabin probable prime test to base 2,
/// 3. Perfect-square rejection,
/// 4. Selfridge Method A parameter selection `(D, P = 1, Q = (1 - D) / 4)`,
/// 5. Strong Lucas probable prime test.
pub fn is_prime_big(n: &BigInt) -> bool {
    let two = BigInt::from(2u8);
    if n < &two {
        return false;
    }
    const SMALL_PRIMES: [u64; 25] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97,
    ];
    for p in SMALL_PRIMES {
        let bp = BigInt::from(p);
        if n == &bp {
            return true;
        }
        if (n % &bp).is_zero() {
            return false;
        }
    }
    if *n < BigInt::from(101u64 * 101u64) {
        return true;
    }

    // Step 2: Strong Miller-Rabin probable prime test to base 2.
    let n_minus_1: BigInt = n - BigInt::one();
    let s_mr = n_minus_1.trailing_zeros().unwrap_or(0) as usize;
    let d_mr: BigInt = &n_minus_1 >> s_mr;
    let mut x = two.modpow(&d_mr, n);
    if !x.is_one() && x != n_minus_1 {
        let mut composite = true;
        for _ in 1..s_mr {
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

    // Step 3: Perfect-square check (guarantees Selfridge Method A terminates).
    let root = n.sqrt();
    if &root * &root == *n {
        return false;
    }

    // Step 4: Selfridge Method A — find first D in 5, -7, 9, -11, 13, -15, ... with (D / n) == -1.
    let mut abs_d: i64 = 5;
    let mut sign: i64 = 1;
    let d_val: i64 = loop {
        let cand = sign * abs_d;
        let cand_big = BigInt::from(cand);
        let j = jacobi_symbol(&cand_big, n);
        if j == -1 {
            break cand;
        }
        if j == 0 {
            let g = BigInt::from(abs_d).gcd(n);
            if g > BigInt::one() && &g < n {
                return false;
            }
        }
        abs_d += 2;
        sign = -sign;
    };

    // Step 5: Strong Lucas probable prime test with P = 1, Q = (1 - D) / 4.
    let q_val: i64 = (1 - d_val) / 4;
    let d_big = BigInt::from(d_val);
    let q_big = BigInt::from(q_val);
    let g_q = q_big.abs().gcd(n);
    if g_q > BigInt::one() && &g_q < n {
        return false;
    }

    let n_plus_1: BigInt = n + BigInt::one();
    let s_luc = n_plus_1.trailing_zeros().unwrap_or(0) as usize;
    let d_luc: BigInt = &n_plus_1 >> s_luc;

    let d_mod = mod_norm(&d_big, n);
    let q_mod = mod_norm(&q_big, n);

    let mut u = BigInt::one();
    let mut v = BigInt::one(); // P = 1
    let mut qk = q_mod.clone();

    let bit_len = d_luc.bits();
    for bit_idx in (0..bit_len.saturating_sub(1)).rev() {
        let u2 = mod_norm(&(&u * &v), n);
        let v2 = mod_norm(&(&v * &v - (&qk << 1)), n);
        let qk2 = mod_norm(&(&qk * &qk), n);
        u = u2;
        v = v2;
        qk = qk2;

        if d_luc.bit(bit_idx) {
            let u_next = div2_mod_odd(&u + &v, n);
            let v_next = div2_mod_odd(&d_mod * &u + &v, n);
            let qk_next = mod_norm(&(&qk * &q_mod), n);
            u = u_next;
            v = v_next;
            qk = qk_next;
        }
    }

    if u.is_zero() || v.is_zero() {
        return true;
    }
    for _ in 1..s_luc {
        v = mod_norm(&(&v * &v - (&qk << 1)), n);
        if v.is_zero() {
            return true;
        }
        qk = mod_norm(&(&qk * &qk), n);
    }
    false
}

fn pollard_rho_step(n: &BigInt) -> Option<BigInt> {
    if n.is_even() {
        return Some(BigInt::from(2));
    }
    for c_u64 in 1u64..=32 {
        let c = BigInt::from(c_u64);
        let mut x = BigInt::from(2u64);
        let mut y = BigInt::from(2u64);
        let mut d = BigInt::one();
        let mut iters = 0usize;
        while d.is_one() && iters < 200_000 {
            x = (&x * &x + &c) % n;
            y = (&y * &y + &c) % n;
            y = (&y * &y + &c) % n;
            let diff = (&x - &y).abs();
            d = diff.gcd(n);
            iters += 1;
        }
        if d > BigInt::one() && &d < n {
            return Some(d);
        }
    }
    None
}

pub fn factor_distinct_primes_big(n: &BigInt) -> Result<Vec<BigInt>, String> {
    if *n <= BigInt::one() {
        return Ok(Vec::new());
    }
    let mut rem = n.clone();
    let mut primes = Vec::new();
    let mut d: u64 = 2;
    while d * d <= 1_000_000_000 && BigInt::from(d) * BigInt::from(d) <= rem {
        let bd = BigInt::from(d);
        if (&rem % &bd).is_zero() {
            primes.push(bd.clone());
            while (&rem % &bd).is_zero() {
                rem /= &bd;
            }
        }
        d += if d == 2 { 1 } else { 2 };
        if d > 100_000 {
            break;
        }
    }
    if rem > BigInt::one() {
        let mut stack = vec![rem];
        while let Some(cur) = stack.pop() {
            if cur <= BigInt::one() {
                continue;
            }
            if is_prime_big(&cur) {
                if !primes.contains(&cur) {
                    primes.push(cur);
                }
                continue;
            }
            let factor = pollard_rho_step(&cur).ok_or_else(|| {
                format!("factorization did not converge for composite integer {cur}")
            })?;
            stack.push(cur / &factor);
            stack.push(factor);
        }
    }
    primes.sort();
    primes.dedup();
    Ok(primes)
}

pub fn totient_big(n: &BigInt) -> Result<BigInt, String> {
    if *n <= BigInt::zero() {
        return Err("totient(n) requires n >= 1".to_string());
    }
    if n.is_one() {
        return Ok(BigInt::one());
    }
    let primes = factor_distinct_primes_big(n)?;
    let mut res = n.clone();
    for p in primes {
        res = (res / &p) * (&p - BigInt::one());
    }
    Ok(res)
}

pub fn is_primitive_root_big(g: &BigInt, p: &BigInt) -> Result<bool, String> {
    let two = BigInt::from(2);
    if p < &two {
        return Err("is_primitive_root(g, p) requires modulus p >= 2".to_string());
    }
    let g_norm = mod_norm(g, p);
    if g_norm.is_zero() {
        return Ok(false);
    }
    if p == &two {
        return Ok(g_norm.is_one());
    }
    if !g_norm.gcd(p).is_one() {
        return Ok(false);
    }
    let phi = if is_prime_big(p) {
        p - BigInt::one()
    } else {
        totient_big(p)?
    };
    if !mod_pow_big(&g_norm, &phi, p)?.is_one() {
        return Ok(false);
    }
    let factors = factor_distinct_primes_big(&phi)?;
    for q in factors {
        let exp = &phi / &q;
        if mod_pow_big(&g_norm, &exp, p)?.is_one() {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn find_generator_big(p: &BigInt) -> Result<BigInt, String> {
    let two = BigInt::from(2);
    if p < &two || !is_prime_big(p) {
        return Err("find_generator(p) requires a prime p >= 2".to_string());
    }
    if p == &two {
        return Ok(BigInt::one());
    }
    let phi = p - BigInt::one();
    let factors = factor_distinct_primes_big(&phi)?;
    let mut g = BigInt::from(2);
    while &g < p {
        let mut is_gen = true;
        for q in &factors {
            let exp = &phi / q;
            if mod_pow_big(&g, &exp, p)?.is_one() {
                is_gen = false;
                break;
            }
        }
        if is_gen {
            return Ok(g);
        }
        g += BigInt::one();
    }
    Err(format!("no generator found for prime {p}"))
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

#[inline]
fn gf_poly_deg_u128(x: u128) -> i32 {
    if x == 0 {
        -1
    } else {
        127 - x.leading_zeros() as i32
    }
}

fn gf_poly_mod_u128(mut a: u128, m: u128) -> u128 {
    let dm = gf_poly_deg_u128(m);
    while a != 0 && gf_poly_deg_u128(a) >= dm {
        let shift = (gf_poly_deg_u128(a) - dm) as u32;
        a ^= m << shift;
    }
    a
}

fn gf_poly_gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = gf_poly_mod_u128(a, b);
        a = b;
        b = r;
    }
    a
}

fn gf_poly_mul_mod_u128(mut a: u128, mut b: u128, m: u128) -> u128 {
    let n = gf_poly_deg_u128(m) as u32;
    let top = 1u128 << n;
    let mut res = 0u128;
    while b != 0 {
        if b & 1 != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a & top != 0 {
            a ^= m;
        }
    }
    res
}

/// STD-11: Rabin irreducibility test for a monic GF(2) polynomial of degree `deg`
/// whose low `deg` bits are `low` (the implied x^deg term is supplied by caller).
pub fn gf_poly_is_irreducible(deg: u8, low: u64) -> bool {
    if deg == 0 || deg > 64 {
        return false;
    }
    if deg == 1 {
        return true;
    }
    let n = deg as u32;
    if low & 1 == 0 {
        return false;
    }
    let mask: u128 = (1u128 << n) - 1;
    let m = (1u128 << n) | ((low as u128) & mask);
    let xpoly = 2u128 % m;
    let mut powers: Vec<u128> = Vec::with_capacity(n as usize + 1);
    powers.push(xpoly);
    for _ in 1..=n {
        let prev = *powers.last().unwrap();
        powers.push(gf_poly_mul_mod_u128(prev, prev, m));
    }
    if powers[n as usize] != xpoly {
        return false;
    }
    let mut temp = n;
    let mut primes = Vec::new();
    let mut d = 2u32;
    while d * d <= temp {
        if temp % d == 0 {
            primes.push(d);
            while temp % d == 0 {
                temp /= d;
            }
        }
        d += 1;
    }
    if temp > 1 {
        primes.push(temp);
    }
    for q in primes {
        let k = n / q;
        let g = gf_poly_gcd_u128(powers[k as usize] ^ xpoly, m);
        if g != 1 {
            return false;
        }
    }
    true
}

pub fn gf_mask(deg: u8) -> u64 {
    if deg >= 64 {
        u64::MAX
    } else if deg == 0 {
        0
    } else {
        (1u64 << deg) - 1
    }
}

pub fn gf_mul_poly(mut a: u64, mut b: u64, deg: u8, poly: u64) -> u64 {
    let mask = gf_mask(deg);
    let hi_bit: u64 = 1u64 << (deg - 1);
    let red: u64 = poly & mask;
    a &= mask;
    b &= mask;
    let mut p: u64 = 0;
    for _ in 0..deg {
        if (b & 1) != 0 {
            p ^= a;
        }
        let carry = (a & hi_bit) != 0;
        a = a.wrapping_shl(1) & mask;
        if carry {
            a ^= red;
        }
        b >>= 1;
    }
    p
}

pub fn gf_inv_poly(a: u64, deg: u8, poly: u64) -> Result<u64, String> {
    let mask = gf_mask(deg);
    let a = a & mask;
    if a == 0 {
        return Err("division by zero in GF(2^n): 0 has no multiplicative inverse".to_string());
    }
    if a == 1 {
        return Ok(1);
    }
    let full_poly: u128 = (1u128 << deg) | ((poly & mask) as u128);
    let mut r0: u128 = full_poly;
    let mut r1: u128 = a as u128;
    let mut t0: u128 = 0;
    let mut t1: u128 = 1;
    while r1 != 0 {
        let d0 = 127 - r0.leading_zeros();
        let d1 = 127 - r1.leading_zeros();
        if d0 < d1 {
            std::mem::swap(&mut r0, &mut r1);
            std::mem::swap(&mut t0, &mut t1);
            continue;
        }
        let shift = d0 - d1;
        r0 ^= r1 << shift;
        t0 ^= t1 << shift;
        if r0 == 0 {
            break;
        }
    }
    if r1 != 1 {
        return Err(format!(
            "element 0x{a:x} is not invertible modulo 0x{full_poly:x} in GF(2^{deg})"
        ));
    }
    Ok((t1 as u64) & mask)
}

pub fn gf_pow_poly(base: u64, exp: &BigInt, deg: u8, poly: u64) -> Result<u64, String> {
    let mask = gf_mask(deg);
    let b = base & mask;
    if exp.is_negative() {
        let inv = gf_inv_poly(b, deg, poly)?;
        return gf_pow_poly(inv, &(-exp), deg, poly);
    }
    if exp.is_zero() {
        return Ok(1);
    }
    if b == 0 {
        return Ok(0);
    }
    let order_m1: BigInt = (BigInt::from(1u8) << (deg as usize)) - 1u8;
    let mut e = if !order_m1.is_zero() {
        exp % &order_m1
    } else {
        exp.clone()
    };
    let mut acc: u64 = 1;
    let mut cur: u64 = b;
    while !e.is_zero() {
        if e.is_odd() {
            acc = gf_mul_poly(acc, cur, deg, poly);
        }
        e >>= 1;
        if !e.is_zero() {
            cur = gf_mul_poly(cur, cur, deg, poly);
        }
    }
    Ok(acc)
}

pub fn gf_rotl(val: u64, deg: u8, shift: i128) -> u64 {
    let mask = gf_mask(deg);
    let v = val & mask;
    let s = shift.rem_euclid(deg as i128) as u32;
    if s == 0 {
        return v;
    }
    if deg == 64 {
        v.rotate_left(s)
    } else {
        ((v << s) | (v >> ((deg as u32) - s))) & mask
    }
}

pub fn gf_rotr(val: u64, deg: u8, shift: i128) -> u64 {
    let mask = gf_mask(deg);
    let v = val & mask;
    let s = shift.rem_euclid(deg as i128) as u32;
    if s == 0 {
        return v;
    }
    if deg == 64 {
        v.rotate_right(s)
    } else {
        ((v >> s) | (v << ((deg as u32) - s))) & mask
    }
}

pub fn make_gf_field(deg: u8, poly: u64) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("GFField".to_string()));
    m.insert("deg".to_string(), Value::Int(deg as i128));
    m.insert("poly".to_string(), Value::Int(poly as i128));
    m.insert(
        "order".to_string(),
        bigint_to_value(BigInt::from(1u8) << (deg as usize)),
    );
    Value::Map(m)
}

pub fn make_mod_ring(modulus: BigInt) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ModRing".to_string()));
    m.insert("modulus".to_string(), bigint_to_value(modulus));
    Value::Map(m)
}

pub fn extract_gf_desc(v: &Value) -> Option<(u8, u64)> {
    if let Value::Map(m) = v {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
            let deg = m.get("deg")?.as_i128().ok()? as u8;
            let poly = m.get("poly")?.as_i128().ok()? as u64;
            return Some((deg, poly));
        }
    }
    None
}

pub fn extract_mod_ring_desc(v: &Value) -> Option<BigInt> {
    if let Value::Map(m) = v {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
            let modulus = value_to_bigint(m.get("modulus")?).ok()?;
            return Some(modulus);
        }
    }
    None
}

pub fn coerce_to_gf(v: &Value, deg: u8, poly: u64) -> Result<Value, String> {
    let mask = gf_mask(deg);
    let val = match v {
        Value::GfElem { val, .. } => *val & mask,
        Value::Byte(b) => (*b as u64) & mask,
        Value::Int(n) => (*n as u64) & mask,
        Value::BigInt(b) => {
            let m = BigInt::from(1u8) << (deg as usize);
            mod_norm(b, &m).to_u64().unwrap_or(0) & mask
        }
        Value::ModInt { val, .. } => {
            let m = BigInt::from(1u8) << (deg as usize);
            mod_norm(val, &m).to_u64().unwrap_or(0) & mask
        }
        other => return Err(format!("GF(2^{deg}) cannot coerce {}", other.type_name())),
    };
    Ok(Value::GfElem { val, deg, poly })
}

pub fn coerce_to_mod_int(v: &Value, modulus: &BigInt) -> Result<Value, String> {
    require_positive_modulus(modulus)?;
    let x = value_to_bigint(v)?;
    Ok(Value::ModInt {
        val: mod_norm(&x, modulus),
        modulus: modulus.clone(),
    })
}

pub fn coerce_into_field_desc(desc: &Value, v: &Value) -> Result<Value, String> {
    if let Some((deg, poly)) = extract_gf_desc(desc) {
        return coerce_to_gf(v, deg, poly);
    }
    if let Some(modulus) = extract_mod_ring_desc(desc) {
        return coerce_to_mod_int(v, &modulus);
    }
    Err(format!(
        "expected GF or Z field/ring descriptor, got {}",
        desc.type_name()
    ))
}

pub fn transpose_value(v: &Value) -> Result<Value, String> {
    if let Value::Matrix {
        field,
        rows,
        cols,
        data,
    } = v
    {
        let mut out = Vec::with_capacity(data.len());
        for c in 0..*cols {
            for r in 0..*rows {
                out.push(data[r * cols + c].clone());
            }
        }
        return Ok(Value::Matrix {
            field: field.clone(),
            rows: *cols,
            cols: *rows,
            data: out,
        });
    }
    let rows = match v {
        Value::List(rs) => rs,
        other => {
            return Err(format!(
                "transpose expects Matrix (or List of Lists), got {}",
                other.type_name()
            ))
        }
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
    if let Value::Matrix {
        rows, cols, data, ..
    } = v
    {
        let mut out = Vec::with_capacity(*rows);
        for r in 0..*rows {
            let mut row = Vec::with_capacity(*cols);
            for c in 0..*cols {
                row.push(value_to_bigint(&data[r * cols + c])?);
            }
            out.push(row);
        }
        return Ok(out);
    }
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

fn det_gf(mut m: Vec<Vec<u64>>, deg: u8, poly: u64) -> Result<u64, String> {
    let n = m.len();
    if n == 0 {
        return Ok(1);
    }
    let mut det = 1u64;
    for col in 0..n {
        let Some(pr) = (col..n).find(|&r| m[r][col] != 0) else {
            return Ok(0);
        };
        if pr != col {
            m.swap(pr, col);
        }
        let pv = m[col][col];
        det = gf_mul_poly(det, pv, deg, poly);
        let pv_inv = gf_inv_poly(pv, deg, poly)?;
        for r in (col + 1)..n {
            if m[r][col] != 0 {
                let factor = gf_mul_poly(m[r][col], pv_inv, deg, poly);
                for c in col..n {
                    m[r][c] ^= gf_mul_poly(factor, m[col][c], deg, poly);
                }
            }
        }
    }
    Ok(det)
}

fn det_exact_big(mut m: Vec<Vec<BigInt>>) -> BigInt {
    let n = m.len();
    if n == 0 {
        return BigInt::one();
    }
    let mut sign: i8 = 1;
    let mut prev_pivot = BigInt::one();
    for k in 0..n {
        if m[k][k].is_zero() {
            let Some(swap_row) = ((k + 1)..n).find(|&r| !m[r][k].is_zero()) else {
                return BigInt::zero();
            };
            m.swap(k, swap_row);
            sign = -sign;
        }
        let pivot = m[k][k].clone();
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = &m[i][j] * &pivot - &m[i][k] * &m[k][j];
                m[i][j] = num / &prev_pivot;
            }
        }
        prev_pivot = pivot;
    }
    if sign < 0 {
        -m[n - 1][n - 1].clone()
    } else {
        m[n - 1][n - 1].clone()
    }
}

fn flatten_collect(v: &Value, out: &mut Vec<Value>) {
    match v {
        Value::List(xs) => {
            for x in xs {
                flatten_collect(x, out);
            }
        }
        Value::Bytes(bs) => {
            for &b in bs {
                out.push(Value::Byte(b));
            }
        }
        Value::Matrix { data, .. } => {
            for x in data {
                flatten_collect(x, out);
            }
        }
        other => out.push(other.clone()),
    }
}

fn reshape_recursive(slice: &[Value], dims: &[usize]) -> Value {
    if dims.len() == 1 {
        return Value::List(slice.to_vec());
    }
    let sub_size: usize = dims[1..].iter().product();
    let mut out = Vec::with_capacity(dims[0]);
    for i in 0..dims[0] {
        out.push(reshape_recursive(
            &slice[i * sub_size..(i + 1) * sub_size],
            &dims[1..],
        ));
    }
    Value::List(out)
}

fn is_callable_value(v: &Value) -> bool {
    match v {
        Value::Closure { .. } | Value::BuiltinFn(_) | Value::Inverse { .. } => true,
        Value::Map(m) => {
            m.contains_key("__call")
                || matches!(
                    m.get("__type").and_then(|t| t.as_str().ok()),
                    Some("GFField" | "ModRing")
                )
        }
        _ => false,
    }
}

fn is_composite_type_expr(ty: &TypeExpr, session: &EvalSession, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    match ty {
        TypeExpr::Array { .. } | TypeExpr::Tuple(_) => true,
        TypeExpr::Named { path, .. } => {
            if let Some(name) = path.last() {
                if let Some(target) = session.type_aliases.get(name) {
                    return is_composite_type_expr(target, session, depth + 1);
                }
            }
            false
        }
        _ => false,
    }
}

fn is_scalar_param_fn(func: &Value, session: &EvalSession) -> bool {
    match func {
        Value::BuiltinFn(tag) => {
            if let Some(fname) = tag.strip_prefix("fn:") {
                if let Some(def) = session.fns.get(fname) {
                    if let Some(first_param) = def.params.first() {
                        if let Some(ty) = &first_param.ty {
                            return !is_composite_type_expr(ty, session, 0);
                        }
                    }
                }
                false
            } else if tag.starts_with("sbox:") {
                true
            } else {
                matches!(tag.as_str(), "Byte" | "int" | "float" | "abs" | "str")
            }
        }
        Value::Inverse { target, .. } => match target.as_ref() {
            Value::BuiltinFn(tag) => {
                if let Some(fname) = tag.strip_prefix("fn:") {
                    if let Some(def) = session.fns.get(fname) {
                        if let Some(first_param) = def.params.first() {
                            if let Some(ty) = &first_param.ty {
                                return !is_composite_type_expr(ty, session, 0);
                            }
                        }
                    }
                    false
                } else if tag.starts_with("sbox:") {
                    true
                } else {
                    false
                }
            }
            Value::Closure { params, .. } => {
                if let Some(first_param) = params.first() {
                    if let Some(ty) = &first_param.ty {
                        return !is_composite_type_expr(ty, session, 0);
                    }
                }
                false
            }
            _ => false,
        },
        Value::Map(m) => {
            matches!(
                m.get("__type").and_then(|v| v.as_str().ok()),
                Some("GFField" | "ModRing")
            ) || matches!(m.get("__call").and_then(|v| v.as_str().ok()), Some("Byte"))
        }
        Value::Closure { params, .. } => {
            if let Some(first_param) = params.first() {
                if let Some(ty) = &first_param.ty {
                    return !is_composite_type_expr(ty, session, 0);
                }
            }
            false
        }
        _ => false,
    }
}

fn map_deep_impl(v: &Value, func: &Value, session: &mut EvalSession) -> Result<Value, String> {
    match v {
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for item in xs {
                out.push(map_deep_impl(item, func, session)?);
            }
            Ok(Value::List(out))
        }
        Value::Bytes(bs) => {
            let mut out = Vec::with_capacity(bs.len());
            for &b in bs {
                out.push(session.invoke_value(
                    func,
                    vec![Value::Byte(b)],
                    Vec::new(),
                    Vec::new(),
                )?);
            }
            Ok(Value::List(out))
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                let mut row = Vec::with_capacity(*cols);
                for c in 0..*cols {
                    row.push(map_deep_impl(&data[r * cols + c], func, session)?);
                }
                out.push(Value::List(row));
            }
            Ok(Value::List(out))
        }
        leaf => session.invoke_value(func, vec![leaf.clone()], Vec::new(), Vec::new()),
    }
}

fn map_shallow_impl(v: &Value, func: &Value, session: &mut EvalSession) -> Result<Value, String> {
    match v {
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for item in xs {
                out.push(session.invoke_value(
                    func,
                    vec![item.clone()],
                    Vec::new(),
                    Vec::new(),
                )?);
            }
            Ok(Value::List(out))
        }
        Value::Bytes(bs) => {
            let mut out = Vec::with_capacity(bs.len());
            for &b in bs {
                out.push(session.invoke_value(
                    func,
                    vec![Value::Byte(b)],
                    Vec::new(),
                    Vec::new(),
                )?);
            }
            Ok(Value::List(out))
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                let row = Value::List(data[r * cols..(r + 1) * cols].to_vec());
                out.push(session.invoke_value(func, vec![row], Vec::new(), Vec::new())?);
            }
            Ok(Value::List(out))
        }
        other => Err(format!(
            "map expects a list, bytes, or matrix, got {}",
            other.type_name()
        )),
    }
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
    if let Some(p) = modulus {
        require_positive_modulus(p)?;
    }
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
    require_positive_modulus(p)?;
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
    require_positive_modulus(p)?;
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
    require_positive_modulus(p)?;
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
        Value::Matrix { rows, .. } => Ok(*rows),
        Value::Str(s) => Ok(s.chars().count()),
        Value::Map(m) => {
            if dist::is_range_value(v) {
                let (start, end, inc, _rev) = dist::range_bounds(v)?;
                let count = dist::range_len(start, end, inc);
                return usize::try_from(count)
                    .map_err(|_| format!("range length {count} exceeds platform usize::MAX"));
            }
            Ok(m.keys().filter(|k| !k.starts_with("__")).count())
        }
        other => Err(format!("len() unsupported for {}", other.type_name())),
    }
}

pub fn call(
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
            Ok(bigint_to_value(totient_big(&n)?))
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
            let (seq, func) = match (&pos_args[0], &pos_args[1]) {
                (s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }), f)
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                (f, s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }))
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                _ => return Err("map expects a list/bytes/matrix and a callable".to_string()),
            };
            if is_scalar_param_fn(func, session) {
                map_deep_impl(seq, func, session)
            } else {
                map_shallow_impl(seq, func, session)
            }
        })(),
        "map2d" => (|| {
            if pos_args.len() != 2 {
                return Err("map2d(m, f) expects 2 arguments".to_string());
            }
            let (seq, func) = match (&pos_args[0], &pos_args[1]) {
                (s @ (Value::List(_) | Value::Matrix { .. }), f) if is_callable_value(f) => (s, f),
                (f, s @ (Value::List(_) | Value::Matrix { .. })) if is_callable_value(f) => (s, f),
                _ => return Err("map2d expects a 2D list/matrix and a callable".to_string()),
            };
            match seq {
                Value::List(rows) => {
                    let mut out = Vec::with_capacity(rows.len());
                    for row in rows {
                        out.push(map_shallow_impl(row, func, session)?);
                    }
                    Ok(Value::List(out))
                }
                Value::Matrix {
                    rows, cols, data, ..
                } => {
                    let mut out = Vec::with_capacity(*rows);
                    for r in 0..*rows {
                        let mut row_out = Vec::with_capacity(*cols);
                        for c in 0..*cols {
                            row_out.push(session.invoke_value(
                                func,
                                vec![data[r * cols + c].clone()],
                                Vec::new(),
                                Vec::new(),
                            )?);
                        }
                        out.push(Value::List(row_out));
                    }
                    Ok(Value::List(out))
                }
                _ => unreachable!(),
            }
        })(),
        "map_deep" => (|| {
            if pos_args.len() != 2 {
                return Err("map_deep(xs, f) expects 2 arguments".to_string());
            }
            let (seq, func) = match (&pos_args[0], &pos_args[1]) {
                (s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }), f)
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                (f, s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }))
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                _ => return Err("map_deep expects a list/bytes/matrix and a callable".to_string()),
            };
            map_deep_impl(seq, func, session)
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
                    "GF(2^n) supports 1 <= n <= 64, got n = {deg_u64}"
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
                if p_big >= limit {
                    let actual_deg = p_big.bits().saturating_sub(1);
                    return Err(format!(
                        "GF(2^{deg}) polynomial 0x{p_big:x} has degree {actual_deg}, expected degree {deg} (top bit 0x{} must be present and no higher bits allowed)",
                        top
                    ));
                }
                let low_big = if (&p_big & &top) != BigInt::zero() {
                    &p_big - &top
                } else {
                    p_big.clone()
                };
                let low = low_big.to_u64().unwrap_or(0);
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
        "Matrix" => (|| {
            let (field_desc, rows_val) = match pos_args.len() {
                1 => (None, &pos_args[0]),
                2 => (Some(pos_args[0].clone()), &pos_args[1]),
                _ => return Err("Matrix(rows) or Matrix(field, rows) expects 1 or 2 arguments".to_string()),
            };
            if let Value::Matrix {
                field: orig_field,
                rows,
                cols,
                data,
            } = rows_val
            {
                if let Some(fd) = field_desc {
                    let mut coerced = Vec::with_capacity(data.len());
                    for cell in data {
                        coerced.push(if extract_gf_desc(&fd).is_some() || extract_mod_ring_desc(&fd).is_some() {
                            coerce_into_field_desc(&fd, cell)?
                        } else {
                            session.invoke_value(&fd, vec![cell.clone()], Vec::new(), Vec::new())?
                        });
                    }
                    return Ok(Value::Matrix {
                        field: Some(Box::new(fd)),
                        rows: *rows,
                        cols: *cols,
                        data: coerced,
                    });
                }
                return Ok(Value::Matrix {
                    field: orig_field.clone(),
                    rows: *rows,
                    cols: *cols,
                    data: data.clone(),
                });
            }
            let row_list = match rows_val {
                Value::List(rs) => rs,
                other => {
                    return Err(format!(
                        "Matrix expects 2D list of rows, got {}",
                        other.type_name()
                    ))
                }
            };
            let rows = row_list.len();
            if rows == 0 {
                return Ok(Value::Matrix {
                    field: field_desc.map(Box::new),
                    rows: 0,
                    cols: 0,
                    data: Vec::new(),
                });
            }
            let first_len = match &row_list[0] {
                Value::List(xs) => xs.len(),
                Value::Bytes(bs) => bs.len(),
                other => {
                    return Err(format!(
                        "Matrix row must be a List or Bytes, got {}",
                        other.type_name()
                    ))
                }
            };
            let mut data = Vec::with_capacity(rows * first_len);
            for r in row_list {
                let cells: Vec<Value> = match r {
                    Value::List(xs) => xs.clone(),
                    Value::Bytes(bs) => bs.iter().map(|b| Value::Byte(*b)).collect(),
                    other => {
                        return Err(format!(
                            "Matrix row must be a List or Bytes, got {}",
                            other.type_name()
                        ))
                    }
                };
                if cells.len() != first_len {
                    return Err(format!(
                        "Matrix rows must have uniform length (expected {first_len}, got {})",
                        cells.len()
                    ));
                }
                for cell in cells {
                    let v = match &field_desc {
                        Some(fd) => {
                            if extract_gf_desc(fd).is_some() || extract_mod_ring_desc(fd).is_some() {
                                coerce_into_field_desc(fd, &cell)?
                            } else {
                                session.invoke_value(fd, vec![cell], Vec::new(), Vec::new())?
                            }
                        }
                        None => cell,
                    };
                    data.push(v);
                }
            }
            Ok(Value::Matrix {
                field: field_desc.map(Box::new),
                rows,
                cols: first_len,
                data,
            })
        })(),
        "flatten" => (|| {
            let v = pos_args.first().ok_or("flatten(xs) expects 1 argument")?;
            let mut leaves = Vec::new();
            flatten_collect(v, &mut leaves);
            if !leaves.is_empty()
                && leaves.iter().all(|x| {
                    matches!(
                        x,
                        Value::Byte(_) | Value::GfElem { deg: 8, .. }
                    )
                })
            {
                let bs: Vec<u8> = leaves
                    .into_iter()
                    .map(|x| match x {
                        Value::Byte(b) => b,
                        Value::GfElem { val, .. } => val as u8,
                        _ => unreachable!(),
                    })
                    .collect();
                Ok(Value::Bytes(bs))
            } else {
                Ok(Value::List(leaves))
            }
        })(),
        "reshape" => (|| {
            if pos_args.len() < 2 {
                return Err("reshape(xs, r, c) or reshape(xs, [dims...]) expects at least 2 arguments".to_string());
            }
            let mut flat = Vec::new();
            flatten_collect(&pos_args[0], &mut flat);
            let dims: Vec<usize> = if pos_args.len() == 2 {
                match &pos_args[1] {
                    Value::List(ds) | Value::Tuple(ds) => ds
                        .iter()
                        .map(|d| {
                            let n = d.as_i128()?;
                            if n < 0 {
                                Err("reshape dimension must be non-negative".to_string())
                            } else {
                                Ok(n as usize)
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                    other => {
                        let n = other.as_i128()?;
                        if n < 0 {
                            return Err("reshape dimension must be non-negative".to_string());
                        }
                        vec![n as usize]
                    }
                }
            } else {
                pos_args[1..]
                    .iter()
                    .map(|d| {
                        let n = d.as_i128()?;
                        if n < 0 {
                            Err("reshape dimension must be non-negative".to_string())
                        } else {
                            Ok(n as usize)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?
            };
            if dims.is_empty() {
                return Err("reshape requires at least one dimension".to_string());
            }
            let expected: usize = dims.iter().try_fold(1usize, |acc, &d| {
                acc.checked_mul(d)
                    .ok_or_else(|| "reshape dimensions overflow".to_string())
            })?;
            if expected != flat.len() {
                return Err(format!(
                    "reshape element count mismatch: cannot reshape {} elements into {:?}",
                    flat.len(),
                    dims
                ));
            }
            Ok(reshape_recursive(&flat, &dims))
        })(),
        "rotl" => (|| {
            if pos_args.len() != 2 {
                return Err("rotl(xs, k) expects 2 arguments".to_string());
            }
            let k = pos_args[1].as_i128()?;
            match &pos_args[0] {
                Value::List(xs) => {
                    if xs.is_empty() {
                        return Ok(Value::List(Vec::new()));
                    }
                    let shift = k.rem_euclid(xs.len() as i128) as usize;
                    let mut out = xs.clone();
                    out.rotate_left(shift);
                    Ok(Value::List(out))
                }
                Value::Bytes(bs) => {
                    if bs.is_empty() {
                        return Ok(Value::Bytes(Vec::new()));
                    }
                    let shift = k.rem_euclid(bs.len() as i128) as usize;
                    let mut out = bs.clone();
                    out.rotate_left(shift);
                    Ok(Value::Bytes(out))
                }
                Value::Byte(b) => {
                    let shift = k.rem_euclid(8) as u32;
                    Ok(Value::Byte(b.rotate_left(shift)))
                }
                Value::GfElem { val, deg, poly } => Ok(Value::GfElem {
                    val: gf_rotl(*val, *deg, k),
                    deg: *deg,
                    poly: *poly,
                }),
                Value::Int(n) => {
                    let shift = k.rem_euclid(64) as u32;
                    Ok(Value::Int(((*n as u64).rotate_left(shift)) as i128))
                }
                other => Err(format!("rotl unsupported for {}", other.type_name())),
            }
        })(),
        "rotr" => (|| {
            if pos_args.len() != 2 {
                return Err("rotr(xs, k) expects 2 arguments".to_string());
            }
            let k = pos_args[1].as_i128()?;
            match &pos_args[0] {
                Value::List(xs) => {
                    if xs.is_empty() {
                        return Ok(Value::List(Vec::new()));
                    }
                    let shift = k.rem_euclid(xs.len() as i128) as usize;
                    let mut out = xs.clone();
                    out.rotate_right(shift);
                    Ok(Value::List(out))
                }
                Value::Bytes(bs) => {
                    if bs.is_empty() {
                        return Ok(Value::Bytes(Vec::new()));
                    }
                    let shift = k.rem_euclid(bs.len() as i128) as usize;
                    let mut out = bs.clone();
                    out.rotate_right(shift);
                    Ok(Value::Bytes(out))
                }
                Value::Byte(b) => {
                    let shift = k.rem_euclid(8) as u32;
                    Ok(Value::Byte(b.rotate_right(shift)))
                }
                Value::GfElem { val, deg, poly } => Ok(Value::GfElem {
                    val: gf_rotr(*val, *deg, k),
                    deg: *deg,
                    poly: *poly,
                }),
                Value::Int(n) => {
                    let shift = k.rem_euclid(64) as u32;
                    Ok(Value::Int(((*n as u64).rotate_right(shift)) as i128))
                }
                other => Err(format!("rotr unsupported for {}", other.type_name())),
            }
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
        "range" => (|| {
            let max_len: u128 = if session.opts.max_steps > 0 {
                (session.opts.max_steps as u128).min(dist::MAX_RANGE_MATERIALIZE as u128)
            } else {
                dist::MAX_RANGE_MATERIALIZE as u128
            };
            match pos_args.len() {
                1 => {
                    let end = pos_args[0].as_i128()?;
                    let count = dist::range_len(0, end, false);
                    if count > max_len {
                        return Err(format!("range length {count} exceeds limit ({max_len})"));
                    }
                    Ok(Value::List((0..end).map(Value::Int).collect()))
                }
                2 => {
                    let start = pos_args[0].as_i128()?;
                    let end = pos_args[1].as_i128()?;
                    let count = dist::range_len(start, end, false);
                    if count > max_len {
                        return Err(format!("range length {count} exceeds limit ({max_len})"));
                    }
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
                            if (out.len() as u128) >= max_len {
                                return Err(format!("range length exceeds limit ({max_len})"));
                            }
                            out.push(Value::Int(cur));
                            match cur.checked_add(step) {
                                Some(next) => cur = next,
                                None => break,
                            }
                        }
                    } else {
                        while cur > end {
                            if (out.len() as u128) >= max_len {
                                return Err(format!("range length exceeds limit ({max_len})"));
                            }
                            out.push(Value::Int(cur));
                            match cur.checked_add(step) {
                                Some(next) => cur = next,
                                None => break,
                            }
                        }
                    }
                    Ok(Value::List(out))
                }
                _ => Err("range expects 1..=3 arguments".to_string()),
            }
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
            let target = pos_args.first().ok_or("det(M, p?) expects matrix")?;
            if let Some(p_arg) = pos_args.get(1) {
                let p = value_to_bigint(p_arg)?;
                require_positive_modulus(&p)?;
                let m = read_matrix_big(target)?;
                let (_, d) = rref_mod(m, &p)?;
                return Ok(bigint_to_value(d));
            }
            // Extract (rows, cols, cells, field_hint)
            let (rows, cols, cells, field_hint): (usize, usize, Vec<Value>, Option<Value>) =
                match target {
                    Value::Matrix {
                        field,
                        rows,
                        cols,
                        data,
                    } => (*rows, *cols, data.clone(), field.as_deref().cloned()),
                    Value::List(rs) => {
                        let r_cnt = rs.len();
                        if r_cnt == 0 {
                            return Ok(Value::Int(1));
                        }
                        let mut flat = Vec::new();
                        let mut c_cnt = None;
                        for r in rs {
                            let Value::List(xs) = r else {
                                return Err("det expects 2D matrix".to_string());
                            };
                            match c_cnt {
                                None => c_cnt = Some(xs.len()),
                                Some(c) if c != xs.len() => {
                                    return Err("det expects rectangular matrix".to_string());
                                }
                                _ => {}
                            }
                            flat.extend(xs.iter().cloned());
                        }
                        (r_cnt, c_cnt.unwrap_or(0), flat, None)
                    }
                    other => {
                        return Err(format!("det expects Matrix or 2D List, got {}", other.type_name()))
                    }
                };
            if rows != cols {
                return Err(format!("det requires a square matrix, got {rows}x{cols}"));
            }
            if rows == 0 {
                if let Some(fd) = &field_hint {
                    if let Some((deg, poly)) = extract_gf_desc(fd) {
                        return Ok(Value::GfElem { val: 1, deg, poly });
                    }
                    if let Some(modulus) = extract_mod_ring_desc(fd) {
                        require_positive_modulus(&modulus)?;
                        return Ok(Value::ModInt {
                            val: mod_norm(&BigInt::one(), &modulus),
                            modulus,
                        });
                    }
                }
                return Ok(Value::Int(1));
            }
            // Determine algebraic domain: GFField, ModRing, or exact integers
            let gf_info = field_hint
                .as_ref()
                .and_then(extract_gf_desc)
                .or_else(|| {
                    cells.iter().find_map(|c| match c {
                        Value::GfElem { deg, poly, .. } => Some((*deg, *poly)),
                        _ => None,
                    })
                });
            if let Some((deg, poly)) = gf_info {
                let mut gm = vec![vec![0u64; cols]; rows];
                for r in 0..rows {
                    for c in 0..cols {
                        let coerced = coerce_to_gf(&cells[r * cols + c], deg, poly)?;
                        if let Value::GfElem { val, .. } = coerced {
                            gm[r][c] = val;
                        }
                    }
                }
                let d = det_gf(gm, deg, poly)?;
                return Ok(Value::GfElem { val: d, deg, poly });
            }
            let mod_info = field_hint
                .as_ref()
                .and_then(extract_mod_ring_desc)
                .or_else(|| {
                    cells.iter().find_map(|c| match c {
                        Value::ModInt { modulus, .. } => Some(modulus.clone()),
                        _ => None,
                    })
                });
            if let Some(modulus) = mod_info {
                require_positive_modulus(&modulus)?;
                let mut bm = vec![vec![BigInt::zero(); cols]; rows];
                for r in 0..rows {
                    for c in 0..cols {
                        bm[r][c] = value_to_bigint(&cells[r * cols + c])?;
                    }
                }
                let d = det_exact_big(bm);
                return Ok(Value::ModInt {
                    val: mod_norm(&d, &modulus),
                    modulus,
                });
            }
            let mut bm = vec![vec![BigInt::zero(); cols]; rows];
            for r in 0..rows {
                for c in 0..cols {
                    bm[r][c] = value_to_bigint(&cells[r * cols + c])?;
                }
            }
            Ok(bigint_to_value(det_exact_big(bm)))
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
            let first = pos_args.first().ok_or("inv(M, p?) expects a matrix or function")?;
            if is_callable_value(first) {
                let mut wrt: Option<String> = None;
                for (k, v) in named_args {
                    if k == "wrt" {
                        match v {
                            Value::Str(s) => wrt = Some(s.clone()),
                            other => {
                                return Err(format!(
                                    "inv(f, wrt = <name>) expects a string parameter name, got {}",
                                    other.type_name()
                                ))
                            }
                        }
                    } else {
                        return Err(format!("unknown named argument `{k}` for inv(f)"));
                    }
                }
                if pos_args.len() > 2 {
                    return Err("inv(f, wrt = \"name\") accepts at most 2 arguments".to_string());
                }
                if let Some(second) = pos_args.get(1) {
                    match second {
                        Value::Str(s) if wrt.is_none() => wrt = Some(s.clone()),
                        _ => {
                            return Err(
                                "inv(f, wrt = \"name\") expects a named wrt string when inverting a function"
                                    .to_string(),
                            )
                        }
                    }
                }
                return session.invert_function_value(first.clone(), wrt);
            }
            let m = read_matrix_big(first)?;
            let n = m.len();
            if n == 0 || m.iter().any(|r| r.len() != n) {
                return Err("inv requires a non-empty square matrix".to_string());
            }
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            require_positive_modulus(&p)?;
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
            let coeffs_val = pos_args
                .first()
                .ok_or_else(|| format!("{name}(coeffs) expects a list of integers"))?;
            let items = match coeffs_val {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "{name} expects a list of integers, got {}",
                        other.type_name()
                    ));
                }
            };
            let mut coeffs = Vec::with_capacity(items.len());
            for item in items {
                let n = item.as_i128()?;
                coeffs.push((n % 3329) as i64);
            }
            let device = named_args
                .iter()
                .find(|(k, _)| k == "device")
                .and_then(|(_, v)| v.as_str().ok())
                .unwrap_or(session.opts.device.as_str())
                .to_string();
            let (out, warning) = if name == "ntt" {
                crate::gpu_kernels::ntt_3329_with_device(&coeffs, &device)?
            } else {
                crate::gpu_kernels::intt_3329_with_device(&coeffs, &device)?
            };
            if let Some(w) = warning {
                if !session.warnings.contains(&w) {
                    session.warnings.push(w.clone());
                }
                session.logs.push(w);
            }
            Ok(Value::List(
                out.into_iter().map(|v| Value::Int(v as i128)).collect(),
            ))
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
                leaves.push(crate::stdlib::value_to_bytes_compact(item)?);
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
        "reversed" => (|| {
            match pos_args.first() {
                Some(v) if dist::is_range_value(v) => {
                    let mut toggled = v.clone();
                    if let Value::Map(m) = &mut toggled {
                        let cur = matches!(m.get("reversed"), Some(Value::Bool(true)));
                        m.insert("reversed".to_string(), Value::Bool(!cur));
                    }
                    Ok(toggled)
                }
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
                _ => Err("reversed expects a range, list, bytes, or string".to_string()),
            }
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
            let mut sort_err: Option<String> = None;
            xs.sort_by(|a, b| {
                if sort_err.is_some() {
                    return std::cmp::Ordering::Equal;
                }
                match crate::eval::compare_values(a, b) {
                    Ok(ord) => ord,
                    Err(e) => {
                        sort_err = Some(format!("sort cannot order values: {e}"));
                        std::cmp::Ordering::Equal
                    }
                }
            });
            if let Some(e) = sort_err {
                return Err(e);
            }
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
        "str" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("str expects 1 argument, got {}", pos_args.len()));
            }
            Ok(Value::Str(match &pos_args[0] {
                Value::Str(s) => s.clone(),
                v => v.to_display_string(),
            }))
        })(),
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
        "bits" => (|| {
            if pos_args.len() < 2 {
                return Err("bits(x, n) expects 2 arguments".to_string());
            }
            let n_i = pos_args[1].as_i128()?;
            if n_i <= 0 || n_i > 65_536 {
                return Err(format!("bits(x, n) width must be in 1..=65536, got {n_i}"));
            }
            let n = n_i as usize;
            let b = value_to_bigint(&pos_args[0])?;
            if b.is_negative() {
                return Err("bits(x, n) expects a non-negative integer".to_string());
            }
            if b.bits() > n as u64 {
                return Err(format!(
                    "bits(x, n): {b} does not fit in {n} bits (no silent truncation; reduce x modulo 2^{n} first if truncation is intended)"
                ));
            }
            let masked = b;
            if n == 8 {
                Ok(Value::Int(masked.to_i128().unwrap_or(0)))
            } else {
                Ok(Value::Bytes(bigint_to_be_bytes_fixed(
                    &masked,
                    (n + 7) / 8,
                )))
            }
        })(),
        "set" => (|| match pos_args.first() {
            Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => {
                Ok(Value::Set(crate::stdlib::set_dedup(xs.clone())))
            }
            None => Ok(Value::Set(Vec::new())),
            _ => Err("set expects an iterable".to_string()),
        })(),
        "diff" | "set_diff" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(A, B) expects 2 arguments"));
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err(format!("{name} expects sets or lists"));
            };
            Ok(Value::Set(crate::stdlib::set_diff_values(a, b)))
        })(),
        "sym_diff" => (|| {
            if pos_args.len() != 2 {
                return Err("sym_diff(A, B) expects 2 arguments".to_string());
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err("sym_diff expects sets or lists".to_string());
            };
            Ok(Value::Set(crate::stdlib::set_sym_diff_values(a, b)))
        })(),
        "is_subset" => (|| {
            if pos_args.len() != 2 {
                return Err("is_subset(A, B) expects 2 arguments".to_string());
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err("is_subset expects sets or lists".to_string());
            };
            Ok(Value::Bool(crate::stdlib::set_is_subset(a, b)))
        })(),
        "is_superset" => (|| {
            if pos_args.len() != 2 {
                return Err("is_superset(A, B) expects 2 arguments".to_string());
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err("is_superset expects sets or lists".to_string());
            };
            Ok(Value::Bool(crate::stdlib::set_is_subset(b, a)))
        })(),
        "list" => (|| match pos_args.first() {
            Some(v) if dist::is_range_value(v) => Ok(Value::List(dist::range_to_vec(v)?)),
            Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => Ok(Value::List(xs.clone())),
            Some(Value::Bytes(bs)) => Ok(Value::List(bs.iter().map(|b| Value::Byte(*b)).collect())),
            Some(Value::Matrix { rows, cols, data, .. }) => {
                let mut out = Vec::with_capacity(*rows);
                for r in 0..*rows {
                    out.push(Value::List(data[r * cols..(r + 1) * cols].to_vec()));
                }
                Ok(Value::List(out))
            }
            Some(Value::Str(s)) => Ok(Value::List(s.chars().map(|c| Value::Str(c.to_string())).collect())),
            None => Ok(Value::List(Vec::new())),
            _ => Err("list expects an iterable".to_string()),
        })(),
        _ => return None,
    };
    let _ = BigInt::from(0).to_usize();
    Some(res)
}

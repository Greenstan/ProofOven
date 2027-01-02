use crate::eval::EvalSession;
use crate::stdlib::bigint_to_value;
use crate::stdlib::default_field_prime;
use crate::stdlib::math::crt_big;
use crate::stdlib::math::is_prime_big;
use crate::stdlib::math::lagrange_interp_at;
use crate::stdlib::math::mod_inv_big;
use crate::stdlib::math::mod_norm;
use crate::stdlib::math::mod_pow_big;
use crate::stdlib::math::poly_eval_mod;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_integer::Integer;
use num_traits::One;
use num_traits::Signed;
use num_traits::Zero;
use rand::RngCore;
use std::collections::BTreeSet;

/// Unbiased uniform rejection sampling in `[0, bound)`.
pub(crate) fn sample_uniform_below<R: RngCore>(rng: &mut R, bound: &BigInt) -> Result<BigInt, String> {
    if *bound <= BigInt::zero() {
        return Err("sample_uniform_below requires positive bound".to_string());
    }
    if *bound == BigInt::one() {
        return Ok(BigInt::zero());
    }
    let bits = bound.bits() as usize;
    let byte_len = bits.div_ceil(8);
    let top_bits = bits % 8;
    let top_mask = if top_bits == 0 {
        0xFFu8
    } else {
        (1u8 << top_bits) - 1
    };
    let mut buf = vec![0u8; byte_len];
    loop {
        rng.fill_bytes(&mut buf);
        buf[0] &= top_mask;
        let cand = BigInt::from_bytes_be(Sign::Plus, &buf);
        if cand < *bound {
            return Ok(cand);
        }
    }
}

// ---------------------------------------------------------------------------
// Prime Sampling & Goldreich-Levin Hard-Core Predicate Helpers
// ---------------------------------------------------------------------------

fn sample_prime<R: RngCore>(rng: &mut R, bits: usize, blum: bool) -> BigInt {
    let byte_len = (bits + 7) / 8;
    let top_bit_in_first_byte = (bits - 1) % 8;
    // Keep bits 0..=top_bit; `1u8 << 8` would overflow when `bits % 8 == 0`.
    let first_byte_mask = 0xFFu8 >> (7 - top_bit_in_first_byte);
    let mut buf = vec![0u8; byte_len];
    loop {
        rng.fill_bytes(&mut buf);
        buf[0] &= first_byte_mask;
        buf[0] |= 1u8 << top_bit_in_first_byte;
        let last = buf.len() - 1;
        buf[last] |= 1u8;
        if blum {
            buf[last] |= 0x03;
        }
        let mut candidate = BigInt::from_bytes_be(Sign::Plus, &buf);
        let step = BigInt::from(if blum { 4 } else { 2 });
        for _ in 0..256 {
            if is_prime_big(&candidate) {
                return candidate;
            }
            candidate += &step;
        }
    }
}

fn sample_coprime<R: RngCore>(rng: &mut R, n: &BigInt) -> BigInt {
    let byte_len = ((n.bits() as usize) + 7) / 8;
    let mut buf = vec![0u8; byte_len.max(1)];
    loop {
        rng.fill_bytes(&mut buf);
        let r = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), n);
        if r > BigInt::one() && r.gcd(n).is_one() {
            return r;
        }
    }
}

fn goldreich_levin_bit_eval(x: &Value, r: &Value) -> Result<i128, String> {
    match (x, r) {
        (Value::Bytes(xb), Value::Bytes(rb)) => {
            if xb.len() != rb.len() {
                return Err(format!(
                    "goldreich_levin_bit requires equal-length byte strings, got {} and {}",
                    xb.len(),
                    rb.len()
                ));
            }
            let mut parity = 0u32;
            for (&a, &b) in xb.iter().zip(rb.iter()) {
                parity ^= (a & b).count_ones();
            }
            Ok((parity & 1) as i128)
        }
        (Value::List(xl) | Value::Tuple(xl), Value::List(rl) | Value::Tuple(rl)) => {
            if xl.len() != rl.len() {
                return Err(format!(
                    "goldreich_levin_bit requires equal-length bit vectors, got {} and {}",
                    xl.len(),
                    rl.len()
                ));
            }
            let mut parity = 0i128;
            for (a, b) in xl.iter().zip(rl.iter()) {
                parity ^= (a.as_i128()? & 1) & (b.as_i128()? & 1);
            }
            Ok(parity & 1)
        }
        _ => {
            let xi = value_to_bigint(x)?;
            let ri = value_to_bigint(r)?;
            let (_, xb) = xi.to_bytes_le();
            let (_, rb) = ri.to_bytes_le();
            let mut parity = 0u32;
            for (&a, &b) in xb.iter().zip(rb.iter()) {
                parity ^= (a & b).count_ones();
            }
            Ok((parity & 1) as i128)
        }
    }
}

pub(super) fn call_pk(
    name: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "Shamir.split" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err("Shamir.split(secret, t, n, p?) expects 3 or 4 args".to_string());
            }
            let secret = value_to_bigint(&pos_args[0])?;
            let t_i = pos_args[1].as_i128()?;
            let n_i = pos_args[2].as_i128()?;
            if t_i <= 0 || n_i < t_i {
                return Err("Shamir.split requires 1 <= t <= n".to_string());
            }
            let t = usize::try_from(t_i).map_err(|_| "Shamir.split t out of range".to_string())?;
            let n = usize::try_from(n_i).map_err(|_| "Shamir.split n out of range".to_string())?;
            if n > 10_000 {
                return Err("Shamir.split requires n <= 10000".to_string());
            }
            let p = pos_args
                .get(3)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            if p <= BigInt::from(2u32) || !is_prime_big(&p) {
                return Err("Shamir.split requires prime modulus p > 2".to_string());
            }
            if BigInt::from(n) >= p {
                return Err(format!(
                    "Shamir.split requires n < p (got n={n}, p={p})"
                ));
            }
            let mut coeffs = Vec::with_capacity(t);
            coeffs.push(mod_norm(&secret, &p));
            for _ in 1..t {
                coeffs.push(sample_uniform_below(&mut session.rng, &p)?);
            }
            let mut shares = Vec::with_capacity(n);
            for i in 1..=n {
                let x = BigInt::from(i as i128);
                let y = poly_eval_mod(&coeffs, &x, &p);
                shares.push(Value::Tuple(vec![bigint_to_value(x), bigint_to_value(y)]));
            }
            Ok(Value::List(shares))
        })(),
        "Shamir.reconstruct" => (|| {
            if pos_args.is_empty() || pos_args.len() > 2 {
                return Err("Shamir.reconstruct(shares, p?) expects 1 or 2 args".to_string());
            }
            let xs = match &pos_args[0] {
                Value::List(xs) => xs,
                _ => return Err("Shamir.reconstruct shares must be a list".to_string()),
            };
            if xs.is_empty() {
                return Err("Shamir.reconstruct requires at least one share".to_string());
            }
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            if p <= BigInt::from(2u32) || !is_prime_big(&p) {
                return Err("Shamir.reconstruct requires prime modulus p > 2".to_string());
            }
            let mut pts = Vec::with_capacity(xs.len());
            let mut seen_x = BTreeSet::new();
            for item in xs {
                match item {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                        let x = mod_norm(&value_to_bigint(&t[0])?, &p);
                        if x.is_zero() {
                            return Err("Shamir.reconstruct: share x-coordinate cannot be 0 mod p".to_string());
                        }
                        if !seen_x.insert(x.clone()) {
                            return Err("Shamir.reconstruct: duplicate share x-coordinate".to_string());
                        }
                        pts.push((x, value_to_bigint(&t[1])?));
                    }
                    other => return Err(format!("invalid share: {other}")),
                }
            }
            Ok(bigint_to_value(lagrange_interp_at(&pts, &BigInt::zero(), &p)?))
        })(),
        "Rabin.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "Rabin.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            if bits < 16 || bits > 512 {
                return Err("Rabin.keygen bit length must be in 16..=512".to_string());
            }
            let half = bits / 2;
            let p = sample_prime(&mut session.rng, half, true);
            let mut q = sample_prime(&mut session.rng, bits - half, true);
            while q == p {
                q = sample_prime(&mut session.rng, bits - half, true);
            }
            let n = &p * &q;
            Ok(Value::Tuple(vec![
                bigint_to_value(n),
                Value::Tuple(vec![bigint_to_value(p), bigint_to_value(q)]),
            ]))
        })(),
        "Rabin.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("Rabin.eval(n, x) expects 2 arguments".to_string());
            }
            let n = value_to_bigint(&pos_args[0])?;
            let x = value_to_bigint(&pos_args[1])?;
            if n <= BigInt::one() {
                return Err("Rabin.eval modulus n must be > 1".to_string());
            }
            Ok(bigint_to_value(mod_pow_big(&x, &BigInt::from(2), &n)?))
        })(),
        "Rabin.invert" => (|| {
            let (p, q, y) = if pos_args.len() == 3 {
                (
                    value_to_bigint(&pos_args[0])?,
                    value_to_bigint(&pos_args[1])?,
                    value_to_bigint(&pos_args[2])?,
                )
            } else if pos_args.len() == 2 {
                match &pos_args[0] {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                        value_to_bigint(&t[0])?,
                        value_to_bigint(&t[1])?,
                        value_to_bigint(&pos_args[1])?,
                    ),
                    _ => {
                        return Err(
                            "Rabin.invert(p, q, y) or Rabin.invert((p, q), y) expects primes p, q and y"
                                .to_string(),
                        );
                    }
                }
            } else {
                return Err("Rabin.invert(p, q, y) expects 3 arguments (or ((p, q), y))".to_string());
            };
            let four = BigInt::from(4);
            let three = BigInt::from(3);
            if p <= BigInt::from(2u32) || q <= BigInt::from(2u32) || p == q {
                return Err("Rabin.invert requires distinct Blum primes p, q > 2".to_string());
            }
            if !is_prime_big(&p) || !is_prime_big(&q) {
                return Err("Rabin.invert requires prime p and q".to_string());
            }
            if mod_norm(&p, &four) != three || mod_norm(&q, &four) != three {
                return Err("Rabin.invert requires Blum primes p == q == 3 (mod 4)".to_string());
            }
            let n = &p * &q;
            if y.is_negative() || y >= n {
                return Err("Rabin.invert: y must satisfy 0 <= y < p * q".to_string());
            }
            let exp_p = (&p + BigInt::one()) >> 2;
            let exp_q = (&q + BigInt::one()) >> 2;
            let rp = mod_pow_big(&y, &exp_p, &p)?;
            let rq = mod_pow_big(&y, &exp_q, &q)?;
            if mod_norm(&(&rp * &rp), &p) != mod_norm(&y, &p)
                || mod_norm(&(&rq * &rq), &q) != mod_norm(&y, &q)
            {
                return Err("Rabin.invert: input y is not a quadratic residue modulo p * q".to_string());
            }
            let root = crt_big(&[(rp, p), (rq, q)])?;
            Ok(bigint_to_value(root))
        })(),
        "GoldwasserMicali.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "GoldwasserMicali.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            if bits < 16 || bits > 512 {
                return Err("GoldwasserMicali.keygen bit length must be in 16..=512".to_string());
            }
            let half = bits / 2;
            let p = sample_prime(&mut session.rng, half, false);
            let mut q = sample_prime(&mut session.rng, bits - half, false);
            while q == p {
                q = sample_prime(&mut session.rng, bits - half, false);
            }
            let n = &p * &q;
            let ep = (&p - BigInt::one()) >> 1;
            let eq = (&q - BigInt::one()) >> 1;
            let p_minus_1 = &p - BigInt::one();
            let q_minus_1 = &q - BigInt::one();
            let x = loop {
                let candidate = sample_coprime(&mut session.rng, &n);
                let lp = mod_pow_big(&candidate, &ep, &p)?;
                let lq = mod_pow_big(&candidate, &eq, &q)?;
                if lp == p_minus_1 && lq == q_minus_1 {
                    break candidate;
                }
            };
            let pk = Value::Tuple(vec![bigint_to_value(n), bigint_to_value(x)]);
            let sk = Value::Tuple(vec![bigint_to_value(p), bigint_to_value(q)]);
            Ok(Value::Tuple(vec![pk, sk]))
        })(),
        "GoldwasserMicali.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.encrypt(pk, bit) expects 2 arguments".to_string());
            }
            let (n, x) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (value_to_bigint(&t[0])?, value_to_bigint(&t[1])?)
                }
                _ => return Err("GoldwasserMicali.encrypt pk must be (n, x)".to_string()),
            };
            if n < BigInt::from(15u32) || n.is_even() {
                return Err("GoldwasserMicali.encrypt requires odd composite modulus n >= 15".to_string());
            }
            if x <= BigInt::one() || x >= n || !x.gcd(&n).is_one() {
                return Err("GoldwasserMicali.encrypt requires 1 < x < n with gcd(x, n) == 1".to_string());
            }
            let bit = match &pos_args[1] {
                Value::Bool(b) => if *b { 1u8 } else { 0u8 },
                other => {
                    let v = other.as_i128()?;
                    if v != 0 && v != 1 {
                        return Err("GoldwasserMicali.encrypt bit must be 0, 1, or Bool".to_string());
                    }
                    v as u8
                }
            };
            let r = sample_coprime(&mut session.rng, &n);
            let r2 = (&r * &r) % &n;
            let ct = if bit == 1 { mod_norm(&(r2 * x), &n) } else { r2 };
            Ok(bigint_to_value(ct))
        })(),
        "GoldwasserMicali.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let p = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => value_to_bigint(&t[0])?,
                _ => return Err("GoldwasserMicali.decrypt sk must be (p, q)".to_string()),
            };
            let ct = value_to_bigint(&pos_args[1])?;
            if p <= BigInt::from(2u32) || !is_prime_big(&p) {
                return Err("GoldwasserMicali.decrypt requires prime p > 2".to_string());
            }
            if ct <= BigInt::zero() || !ct.gcd(&p).is_one() {
                return Err("GoldwasserMicali.decrypt requires ciphertext coprime to p".to_string());
            }
            let ep = (&p - BigInt::one()) >> 1;
            let legendre = mod_pow_big(&ct, &ep, &p)?;
            Ok(Value::Int(if legendre.is_one() { 0 } else { 1 }))
        })(),
        "Paillier.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "Paillier.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            if bits < 16 || bits > 512 {
                return Err("Paillier.keygen bit length must be in 16..=512".to_string());
            }
            let half = bits / 2;
            let (n, lambda, mu) = loop {
                let p = sample_prime(&mut session.rng, half, false);
                let mut q = sample_prime(&mut session.rng, bits - half, false);
                while q == p {
                    q = sample_prime(&mut session.rng, bits - half, false);
                }
                let n = &p * &q;
                let pm1 = &p - BigInt::one();
                let qm1 = &q - BigInt::one();
                let lambda = pm1.lcm(&qm1);
                if n.gcd(&lambda).is_one() {
                    let mu = mod_inv_big(&lambda, &n)?;
                    break (n, lambda, mu);
                }
            };
            let g = &n + BigInt::one();
            let pk = Value::Tuple(vec![bigint_to_value(n.clone()), bigint_to_value(g)]);
            let sk = Value::Tuple(vec![
                bigint_to_value(n),
                bigint_to_value(lambda),
                bigint_to_value(mu),
            ]);
            Ok(Value::Tuple(vec![pk, sk]))
        })(),
        "Paillier.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.encrypt(pk, m) expects 2 arguments".to_string());
            }
            let (n, g) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (value_to_bigint(&t[0])?, value_to_bigint(&t[1])?)
                }
                _ => return Err("Paillier.encrypt pk must be (n, g)".to_string()),
            };
            if n < BigInt::from(15u32) || n.is_even() {
                return Err("Paillier.encrypt requires odd composite modulus n >= 15".to_string());
            }
            let n2 = &n * &n;
            if g <= BigInt::one() || g >= n2 || !g.gcd(&n2).is_one() {
                return Err("Paillier.encrypt requires 1 < g < n^2 with gcd(g, n^2) == 1".to_string());
            }
            let m = mod_norm(&value_to_bigint(&pos_args[1])?, &n);
            let r = sample_coprime(&mut session.rng, &n);
            let gm = mod_pow_big(&g, &m, &n2)?;
            let rn = mod_pow_big(&r, &n, &n2)?;
            let ct = (gm * rn) % &n2;
            Ok(bigint_to_value(ct))
        })(),
        "Paillier.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let (n, lambda, mu) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 3 => (
                    value_to_bigint(&t[0])?,
                    value_to_bigint(&t[1])?,
                    value_to_bigint(&t[2])?,
                ),
                _ => return Err("Paillier.decrypt sk must be (n, lambda, mu)".to_string()),
            };
            let ct = value_to_bigint(&pos_args[1])?;
            if n < BigInt::from(15u32) || n.is_even() || lambda <= BigInt::zero() || mu <= BigInt::zero() || !mu.gcd(&n).is_one() {
                return Err("Paillier.decrypt requires valid (n, lambda, mu)".to_string());
            }
            let n2 = &n * &n;
            if ct <= BigInt::zero() || ct >= n2 || !ct.gcd(&n2).is_one() {
                return Err("Paillier.decrypt requires ciphertext in (0, n^2) coprime to n^2".to_string());
            }
            let u = mod_pow_big(&ct, &lambda, &n2)?;
            let l = (u - BigInt::one()) / &n;
            let m = mod_norm(&(l * mu), &n);
            Ok(bigint_to_value(m))
        })(),
        "goldreich_levin_bit" => (|| {
            if pos_args.len() != 2 {
                return Err("goldreich_levin_bit(x, r) expects 2 arguments".to_string());
            }
            Ok(Value::Int(goldreich_levin_bit_eval(&pos_args[0], &pos_args[1])?))
        })(),
        _ => return None,
    };
    Some(res)
}

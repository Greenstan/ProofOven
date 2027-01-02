use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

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
pub(super) fn require_positive_modulus(p: &BigInt) -> Result<(), String> {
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

fn pollard_rho_step_budget(n: &BigInt, remaining: &mut usize) -> Result<Option<BigInt>, String> {
    if n.is_even() {
        return Ok(Some(BigInt::from(2)));
    }
    for c_u64 in 1u64..=32 {
        let c = BigInt::from(c_u64);
        let mut x = BigInt::from(2u64);
        let mut y = BigInt::from(2u64);
        let mut d = BigInt::one();
        let mut iters = 0usize;
        while d.is_one() && iters < 200_000 {
            if *remaining == 0 {
                return Err(format!(
                    "factorization exceeded step budget while factoring composite integer {n}"
                ));
            }
            *remaining -= 1;
            x = (&x * &x + &c) % n;
            y = (&y * &y + &c) % n;
            y = (&y * &y + &c) % n;
            let diff = (&x - &y).abs();
            d = diff.gcd(n);
            iters += 1;
        }
        if d > BigInt::one() && &d < n {
            return Ok(Some(d));
        }
    }
    Ok(None)
}

pub fn factor_distinct_primes_big_budget(
    n: &BigInt,
    max_steps: usize,
) -> Result<Vec<BigInt>, String> {
    if *n <= BigInt::one() {
        return Ok(Vec::new());
    }
    let mut remaining = if max_steps == 0 {
        usize::MAX
    } else {
        max_steps
    };
    let mut rem = n.clone();
    let mut primes = Vec::new();
    let mut d: u64 = 2;
    while d * d <= 1_000_000_000 && BigInt::from(d) * BigInt::from(d) <= rem {
        if remaining == 0 {
            return Err(format!(
                "factorization exceeded step budget ({max_steps}) while factoring {n}"
            ));
        }
        remaining -= 1;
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
            let factor = pollard_rho_step_budget(&cur, &mut remaining)?.ok_or_else(|| {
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

pub fn factor_distinct_primes_big(n: &BigInt) -> Result<Vec<BigInt>, String> {
    factor_distinct_primes_big_budget(n, 0)
}

pub fn totient_big_budget(n: &BigInt, max_steps: usize) -> Result<BigInt, String> {
    if *n <= BigInt::zero() {
        return Err("totient(n) requires n >= 1".to_string());
    }
    if n.is_one() {
        return Ok(BigInt::one());
    }
    let primes = factor_distinct_primes_big_budget(n, max_steps)?;
    let mut res = n.clone();
    for p in primes {
        res = (res / &p) * (&p - BigInt::one());
    }
    Ok(res)
}

pub fn totient_big(n: &BigInt) -> Result<BigInt, String> {
    totient_big_budget(n, 0)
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

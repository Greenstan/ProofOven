use num_bigint::BigInt;
use num_traits::{One, Zero};

use super::field::{is_prime_bigint, mod_add, mod_inv, mod_mul, mod_neg, mod_norm, mod_sub};

// ============================================================================
// Univariate Polynomial Arithmetic & Root Finding over F_p (Cantor-Zassenhaus)
// ============================================================================

fn uni_trim(mut a: Vec<BigInt>, p: &BigInt) -> Vec<BigInt> {
    for c in &mut a {
        *c = mod_norm(c, p);
    }
    while a.last().is_some_and(Zero::is_zero) {
        a.pop();
    }
    a
}

fn uni_monic(mut a: Vec<BigInt>, p: &BigInt) -> Vec<BigInt> {
    a = uni_trim(a, p);
    if let Some(lc) = a.last().cloned()
        && !lc.is_one()
        && let Some(inv) = mod_inv(&lc, p)
    {
        for c in &mut a {
            *c = mod_mul(c, &inv, p);
        }
    }
    a
}

fn uni_sub(a: &[BigInt], b: &[BigInt], p: &BigInt) -> Vec<BigInt> {
    let n = a.len().max(b.len());
    let mut out = vec![BigInt::zero(); n];
    for (i, slot) in out.iter_mut().enumerate() {
        let av = a.get(i).cloned().unwrap_or_else(BigInt::zero);
        let bv = b.get(i).cloned().unwrap_or_else(BigInt::zero);
        *slot = mod_sub(&av, &bv, p);
    }
    uni_trim(out, p)
}

fn uni_mul(a: &[BigInt], b: &[BigInt], p: &BigInt) -> Vec<BigInt> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigInt::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if cb.is_zero() {
                continue;
            }
            let prod = mod_mul(ca, cb, p);
            out[i + j] = mod_add(&out[i + j], &prod, p);
        }
    }
    uni_trim(out, p)
}

fn uni_div_rem(a: &[BigInt], b: &[BigInt], p: &BigInt) -> Option<(Vec<BigInt>, Vec<BigInt>)> {
    let mut rem = uni_trim(a.to_vec(), p);
    let div = uni_trim(b.to_vec(), p);
    let lc = div.last()?;
    if rem.len() < div.len() {
        return Some((Vec::new(), rem));
    }
    let inv_lc = mod_inv(lc, p)?;
    let mut quot = vec![BigInt::zero(); rem.len() - div.len() + 1];
    while rem.len() >= div.len() {
        let shift = rem.len() - div.len();
        let coeff = mod_mul(rem.last()?, &inv_lc, p);
        quot[shift] = coeff.clone();
        for (i, d) in div.iter().enumerate() {
            let sub_val = mod_mul(d, &coeff, p);
            rem[shift + i] = mod_sub(&rem[shift + i], &sub_val, p);
        }
        while rem.last().is_some_and(Zero::is_zero) {
            rem.pop();
        }
    }
    Some((uni_trim(quot, p), rem))
}

fn uni_gcd(mut a: Vec<BigInt>, mut b: Vec<BigInt>, p: &BigInt) -> Option<Vec<BigInt>> {
    a = uni_trim(a, p);
    b = uni_trim(b, p);
    while !b.is_empty() {
        let (_, r) = uni_div_rem(&a, &b, p)?;
        a = b;
        b = r;
    }
    Some(uni_monic(a, p))
}

fn uni_pow_mod(base: &[BigInt], exp: &BigInt, modulus: &[BigInt], p: &BigInt) -> Option<Vec<BigInt>> {
    let mut result = vec![BigInt::one()];
    let (_, mut cur) = uni_div_rem(base, modulus, p)?;
    let bits = exp.bits();
    for bit_idx in 0..bits {
        if exp.bit(bit_idx) {
            let prod = uni_mul(&result, &cur, p);
            result = uni_div_rem(&prod, modulus, p)?.1;
        }
        let sq = uni_mul(&cur, &cur, p);
        cur = uni_div_rem(&sq, modulus, p)?.1;
    }
    Some(result)
}

fn uni_eval(f: &[BigInt], x: &BigInt, p: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in f.iter().rev() {
        acc = mod_add(&mod_mul(&acc, x, p), c, p);
    }
    acc
}

/// Deterministic SplitMix64 PRNG for reproducible Cantor-Zassenhaus splitting.
struct DetRng {
    state: u64,
}

impl DetRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_mod(&mut self, p: &BigInt) -> BigInt {
        let words = ((p.bits() as usize) / 64) + 2;
        let mut acc = BigInt::zero();
        for _ in 0..words {
            acc = (acc << 64) + BigInt::from(self.next_u64());
        }
        mod_norm(&acc, p)
    }
}

/// Find all distinct roots in `F_p` of a univariate polynomial `coeffs[0] + coeffs[1]*x + ...`.
///
/// Uses exact polynomial GCD with `x^p - x` followed by deterministic
/// Cantor-Zassenhaus root splitting. Returns `None` if `prime` is not prime,
/// `coeffs` is the zero polynomial, or `max_steps` is exceeded.
pub fn univariate_roots(
    coeffs: &[BigInt],
    prime: &BigInt,
    max_steps: usize,
) -> Option<Vec<BigInt>> {
    if !is_prime_bigint(prime) {
        return None;
    }
    let f = uni_monic(coeffs.to_vec(), prime);
    if f.is_empty() {
        // Zero polynomial vanishes on all elements of F_p; do not report 0 roots.
        return None;
    }
    if f.len() == 1 {
        return Some(Vec::new());
    }
    if f.len() == 2 {
        return Some(vec![mod_neg(&f[0], prime)]);
    }

    // Special case p == 2.
    if *prime == BigInt::from(2) {
        let mut roots = Vec::new();
        for cand in [BigInt::zero(), BigInt::one()] {
            if uni_eval(&f, &cand, prime).is_zero() {
                roots.push(cand);
            }
        }
        return Some(roots);
    }

    // Compute g(x) = gcd(f(x), x^p - x mod f(x)), which is the product of all
    // distinct linear factors (x - r) with r in F_p.
    let x_poly = vec![BigInt::zero(), BigInt::one()];
    let xp_mod = uni_pow_mod(&x_poly, prime, &f, prime)?;
    let xp_minus_x = uni_sub(&xp_mod, &x_poly, prime);
    let g = uni_gcd(f, xp_minus_x, prime)?;

    if g.len() <= 1 {
        return Some(Vec::new());
    }

    let half_p_minus_1 = (prime - BigInt::one()) >> 1;
    let mut stack: Vec<Vec<BigInt>> = vec![g];
    let mut roots: Vec<BigInt> = Vec::new();
    let mut rng = DetRng::new(0x5052_4F4F_464F_5645); // "PROOFOVE"
    let mut steps = 0usize;

    while let Some(h) = stack.pop() {
        if h.len() <= 1 {
            continue;
        }
        if h.len() == 2 {
            roots.push(mod_neg(&h[0], prime));
            continue;
        }

        let mut split = false;
        while steps < max_steps {
            steps += 1;
            let a = rng.next_mod(prime);

            // Check if `a` itself is a root.
            if uni_eval(&h, &a, prime).is_zero() {
                let lin = vec![mod_neg(&a, prime), BigInt::one()];
                let (q, _) = uni_div_rem(&h, &lin, prime)?;
                roots.push(a);
                if q.len() > 1 {
                    stack.push(uni_monic(q, prime));
                }
                split = true;
                break;
            }

            // Compute gcd(h(x), (x + a)^((p-1)/2) - 1 mod h(x)).
            let x_plus_a = vec![a, BigInt::one()];
            let pwr = uni_pow_mod(&x_plus_a, &half_p_minus_1, &h, prime)?;
            let t = uni_sub(&pwr, &[BigInt::one()], prime);
            let d = uni_gcd(h.clone(), t, prime)?;
            if d.len() > 1 && d.len() < h.len() {
                let (q, _) = uni_div_rem(&h, &d, prime)?;
                stack.push(d);
                stack.push(uni_monic(q, prime));
                split = true;
                break;
            }
        }

        if !split {
            return None;
        }
    }

    roots.sort();
    roots.dedup();
    Some(roots)
}

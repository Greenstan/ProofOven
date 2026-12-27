// Rust B4: Math (CRT, egcd, mod_inv, is_prime) + P-256 ECC + Shamir (3,5) SS
use num_bigint::BigInt;
use num_traits::{One, Zero};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use std::env;

fn mod_norm(a: &BigInt, m: &BigInt) -> BigInt {
    let r = a % m;
    if r < BigInt::zero() { r + m } else { r }
}

fn egcd(a: BigInt, b: BigInt) -> (BigInt, BigInt, BigInt) {
    let (mut old_r, mut r) = (a, b);
    let (mut old_s, mut s) = (BigInt::one(), BigInt::zero());
    let (mut old_t, mut t) = (BigInt::zero(), BigInt::one());
    while !r.is_zero() {
        let q = &old_r / &r;
        let nr = old_r - &q * &r;
        let ns = old_s - &q * &s;
        let nt = old_t - &q * &t;
        old_r = r; r = nr;
        old_s = s; s = ns;
        old_t = t; t = nt;
    }
    (old_r, old_s, old_t)
}

fn mod_inv(a: &BigInt, m: &BigInt) -> BigInt {
    let (g, x, _) = egcd(mod_norm(a, m), m.clone());
    assert_eq!(g, BigInt::one());
    mod_norm(&x, m)
}

fn crt(pairs: &[(i64, i64)]) -> BigInt {
    let big_m: BigInt = pairs.iter().map(|(_, m)| BigInt::from(*m)).product();
    let mut acc = BigInt::zero();
    for &(r, m) in pairs {
        let mb = BigInt::from(m);
        let mi = &big_m / &mb;
        let inv = mod_inv(&mi, &mb);
        acc = (acc + BigInt::from(r) * mi * inv) % &big_m;
    }
    mod_norm(&acc, &big_m)
}

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p { return true; }
        if n % p == 0 { return false; }
    }
    let mut d = n - 1;
    let mut s = 0;
    while d % 2 == 0 { d /= 2; s += 1; }
    for a in [2u64, 325, 9375, 28178, 450775, 9780504, 1795265022] {
        if a % n == 0 { continue; }
        let mut x = BigInt::from(a).modpow(&BigInt::from(d), &BigInt::from(n));
        if x == BigInt::one() || x == BigInt::from(n - 1) { continue; }
        let mut comp = true;
        for _ in 0..s - 1 {
            x = (&x * &x) % BigInt::from(n);
            if x == BigInt::from(n - 1) { comp = false; break; }
        }
        if comp { return false; }
    }
    true
}

fn ec_add(p1: Option<(BigInt, BigInt)>, p2: Option<(BigInt, BigInt)>, p: &BigInt, a: &BigInt) -> Option<(BigInt, BigInt)> {
    let (x1, y1) = match p1 { Some(v) => v, None => return p2 };
    let (x2, y2) = match p2 { Some(v) => v, None => return Some((x1, y1)) };
    if x1 == x2 && mod_norm(&(&y1 + &y2), p).is_zero() { return None; }
    let lam = if x1 == x2 && y1 == y2 {
        mod_norm(&((BigInt::from(3) * &x1 * &x1 + a) * mod_inv(&(BigInt::from(2) * &y1), p)), p)
    } else {
        mod_norm(&((&y2 - &y1) * mod_inv(&(&x2 - &x1), p)), p)
    };
    let x3 = mod_norm(&(&lam * &lam - &x1 - &x2), p);
    let y3 = mod_norm(&(&lam * (&x1 - &x3) - &y1), p);
    Some((x3, y3))
}

fn ec_mul(mut k: u64, pt: (BigInt, BigInt), p: &BigInt, a: &BigInt) -> Option<(BigInt, BigInt)> {
    let mut acc = None;
    let mut base = Some(pt);
    while k > 0 {
        if (k & 1) == 1 { acc = ec_add(acc, base.clone(), p, a); }
        base = ec_add(base.clone(), base, p, a);
        k >>= 1;
    }
    acc
}

fn shamir_split(secret: i64, t: usize, n: usize, p: &BigInt, rng: &mut StdRng) -> Vec<(BigInt, BigInt)> {
    let mut coeffs = vec![mod_norm(&BigInt::from(secret), p)];
    for _ in 1..t { coeffs.push(BigInt::from(rng.gen::<u64>()) % p); }
    (1..=n).map(|x| {
        let xb = BigInt::from(x);
        let mut y = BigInt::zero();
        let mut xp = BigInt::one();
        for c in &coeffs {
            y = (y + c * &xp) % p;
            xp = (&xp * &xb) % p;
        }
        (xb, y)
    }).collect()
}

fn shamir_reconstruct(shares: &[(BigInt, BigInt)], p: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for (i, (xi, yi)) in shares.iter().enumerate() {
        let (mut num, mut den) = (BigInt::one(), BigInt::one());
        for (j, (xj, _)) in shares.iter().enumerate() {
            if i != j {
                num = mod_norm(&(&num * (-xj)), p);
                den = mod_norm(&(&den * (xi - xj)), p);
            }
        }
        acc = mod_norm(&(acc + yi * num * mod_inv(&den, p)), p);
    }
    acc
}

fn main() {
    let n: i64 = env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(10);
    let p = BigInt::parse_bytes(b"ffffffff00000001000000000000000000000000ffffffffffffffffffffffff", 16).unwrap();
    let a = &p - BigInt::from(3);
    let g = (
        BigInt::parse_bytes(b"6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296", 16).unwrap(),
        BigInt::parse_bytes(b"4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5", 16).unwrap(),
    );
    let shamir_p = (BigInt::one() << 61) - BigInt::one();
    let mut rng = StdRng::seed_from_u64(0x5052_4F4F);

    for i in 1..=n {
        let x = crt(&[(2, 3), (3, 5), (2, 7), (i % 11, 11)]);
        assert_eq!(&x % 3, BigInt::from(2));
        assert_eq!(&x % 5, BigInt::from(3));
        assert_eq!(&x % 7, BigInt::from(2));
        assert_eq!(&x % 11, BigInt::from(i % 11));
        let (gd, s, t) = egcd(BigInt::from(240 + i), BigInt::from(46));
        assert_eq!(BigInt::from(240 + i) * s + BigInt::from(46) * t, gd);
        assert_eq!((BigInt::from(17) * mod_inv(&BigInt::from(17), &BigInt::from(3120))) % 3120, BigInt::one());
        assert!(is_prime(65537));
        let (ka, kb) = (1000 + i as u64, 2000 + i as u64);
        assert_eq!(
            ec_add(ec_mul(ka, g.clone(), &p, &a), ec_mul(kb, g.clone(), &p, &a), &p, &a),
            ec_mul(ka + kb, g.clone(), &p, &a)
        );
        let sh = shamir_split(424242 + i, 3, 5, &shamir_p, &mut rng);
        assert_eq!(
            shamir_reconstruct(&[sh[0].clone(), sh[2].clone(), sh[4].clone()], &shamir_p),
            BigInt::from(424242 + i)
        );
    }
}

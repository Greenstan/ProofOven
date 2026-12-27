use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use proofoven_lattice::{
    babai_cvp, bkz_reduce, bsgs_mod_p, coppersmith_small_root, hastad_crt_root_check, lll_reduce,
    pollard_rho_mod_p, solve_hnp_lattice, vec_norm_sq, wiener_continued_fraction_check, HnpSample,
};

fn bi(s: &str) -> BigInt {
    if let Some(hex) = s.strip_prefix("0x") {
        BigInt::parse_bytes(hex.as_bytes(), 16).unwrap()
    } else {
        BigInt::parse_bytes(s.as_bytes(), 10).unwrap()
    }
}

fn mod_norm(a: &BigInt, n: &BigInt) -> BigInt {
    let r = a % n;
    if r.is_negative() { r + n } else { r }
}

fn mod_inv(a: &BigInt, n: &BigInt) -> BigInt {
    let eg = mod_norm(a, n).extended_gcd(n);
    assert!(eg.gcd.is_one());
    mod_norm(&eg.x, n)
}

#[test]
fn lll_and_bkz_find_short_vectors() {
    let basis = vec![
        vec![BigInt::from(1), BigInt::from(1), BigInt::from(1)],
        vec![BigInt::from(-1), BigInt::from(0), BigInt::from(2)],
        vec![BigInt::from(3), BigInt::from(5), BigInt::from(6)],
    ];
    let red = lll_reduce(&basis, 0.99);
    // Known shortest vector has norm^2 = 2: (0, 1, -1) or similar
    let min_norm = red.iter().map(|r| vec_norm_sq(r)).min().unwrap();
    assert!(min_norm <= BigInt::from(2), "min_norm = {min_norm}");

    let bkz = bkz_reduce(&basis, 3, 4);
    let min_bkz = bkz.iter().map(|r| vec_norm_sq(r)).min().unwrap();
    assert!(min_bkz <= min_norm);
}

#[test]
fn babai_cvp_recovers_nearest_lattice_point() {
    let basis = vec![
        vec![BigInt::from(10), BigInt::from(0), BigInt::from(0)],
        vec![BigInt::from(0), BigInt::from(10), BigInt::from(0)],
        vec![BigInt::from(0), BigInt::from(0), BigInt::from(10)],
    ];
    let red = lll_reduce(&basis, 0.99);
    let target = vec![BigInt::from(31), BigInt::from(-19), BigInt::from(42)];
    let closest = babai_cvp(&red, &target);
    assert_eq!(
        closest,
        vec![BigInt::from(30), BigInt::from(-20), BigInt::from(40)]
    );
}

#[test]
fn hnp_recovers_synthetic_scalar_with_8bit_msb_bias() {
    // 128-bit prime order
    let n = bi("0xffffffffffffffffffffffffffffff61");
    let secret_d = bi("0x123456789abcdef0fedcba9876543211");
    let msb_bits = 8usize;
    let k_bits = (n.bits() as usize) - msb_bits;

    let mut state: u128 = 0x9e37_79b9_7f4a_7c15_1234_5678_9abc_def0;
    let mut next_u128 = || -> u128 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        state
    };

    let mut samples = Vec::new();
    for _ in 0..24 {
        let r = mod_norm(&BigInt::from(next_u128()), &n);
        let h = mod_norm(&BigInt::from(next_u128()), &n);
        let mask = (BigInt::one() << k_bits) - BigInt::one();
        let k = (BigInt::from(next_u128()) & mask) | BigInt::one();
        let s = mod_norm(&(mod_inv(&k, &n) * (&h + &r * &secret_d)), &n);
        samples.push(HnpSample {
            r,
            s,
            h,
            known_msb_bits: msb_bits,
            known_msb_val: BigInt::zero(),
        });
    }

    let recovered = solve_hnp_lattice(&n, &samples, Some(&|cand| cand == &secret_d));
    assert_eq!(recovered, Some(secret_d));

    // Negative check: insufficient samples (1 sample) returns None (0% false positives)
    assert_eq!(solve_hnp_lattice(&n, &samples[..1], None), None);
}

#[test]
fn hnp_recovers_256bit_p256_order_scalar_with_msb_bias() {
    // Real 256-bit NIST P-256 curve order
    let n = bi("0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551");
    assert_eq!(n.bits(), 256);

    // Synthetic 256-bit private scalar d in [1, n - 1]
    let secret_d = bi("0x5a7c3e91b2d4f0864219a8c3e7f0123498765432fedcba0987654321abcdef17");
    assert!(secret_d > BigInt::zero() && secret_d < n);

    let msb_bits = 12usize;
    let k_bits = (n.bits() as usize) - msb_bits;
    let num_samples = 36usize;

    let mut state: u128 = 0x243f_6a88_85a3_08d3_1319_8a2e_0370_7344;
    let mut next_u128 = || -> u128 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state
    };
    let mut next_u256 = || -> BigInt {
        let hi = BigInt::from(next_u128());
        let lo = BigInt::from(next_u128());
        (hi << 128) | lo
    };

    let mask = (BigInt::one() << k_bits) - BigInt::one();
    let mut samples = Vec::with_capacity(num_samples);
    for _ in 0..num_samples {
        let r = mod_norm(&next_u256(), &n);
        let h = mod_norm(&next_u256(), &n);
        let k = (next_u256() & &mask) | BigInt::one();
        assert_eq!((&k >> k_bits), BigInt::zero());
        let s = mod_norm(&(mod_inv(&k, &n) * (&h + &r * &secret_d)), &n);
        samples.push(HnpSample {
            r,
            s,
            h,
            known_msb_bits: msb_bits,
            known_msb_val: BigInt::zero(),
        });
    }

    let t0 = std::time::Instant::now();
    let recovered = solve_hnp_lattice(&n, &samples, Some(&|cand| cand == &secret_d));
    let elapsed = t0.elapsed();
    assert_eq!(
        recovered,
        Some(secret_d.clone()),
        "expected 256-bit P-256 HNP LLL recovery (elapsed={elapsed:?})"
    );
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "256-bit P-256 HNP LLL recovery took {elapsed:?}, expected < 2s"
    );

    // Negative / unbiased check: full 256-bit nonces (MSB forced non-zero) must return None
    let high_bit = BigInt::one() << (n.bits() as usize - 1);
    let mut unbiased = Vec::with_capacity(num_samples);
    for _ in 0..num_samples {
        let r = mod_norm(&next_u256(), &n);
        let h = mod_norm(&next_u256(), &n);
        let k = mod_norm(&((next_u256() | &high_bit) | BigInt::one()), &n);
        let s = mod_norm(&(mod_inv(&k, &n) * (&h + &r * &secret_d)), &n);
        unbiased.push(HnpSample {
            r,
            s,
            h,
            known_msb_bits: msb_bits,
            known_msb_val: BigInt::zero(),
        });
    }
    assert_eq!(
        solve_hnp_lattice(&n, &unbiased, Some(&|cand| cand == &secret_d)),
        None,
        "unbiased 256-bit P-256 signatures must not produce a false positive"
    );
    assert_eq!(
        solve_hnp_lattice(&n, &unbiased, None),
        None,
        "unbiased 256-bit P-256 signatures without oracle must return None"
    );
}

#[test]
fn wiener_checks_weak_vs_strong_rsa_modulus() {
    // Synthetic small-d RSA key where d < (1/3) N^(1/4)
    let p = bi("100000000000000000039");
    let q = bi("100000000000000000151");
    let n = &p * &q;
    let phi = (&p - 1) * (&q - 1);
    let weak_d = BigInt::from(10007);
    let weak_e = mod_inv(&weak_d, &phi);

    let wit = wiener_continued_fraction_check(&n, &weak_e).expect("weak d should be found");
    assert_eq!(&wit.p * &wit.q, n);
    assert_eq!(wit.d, weak_d);

    // Strong standard e = 65537 -> large d -> returns None
    assert_eq!(wiener_continued_fraction_check(&n, &BigInt::from(65537)), None);
}

#[test]
fn hastad_crt_root_recovers_broadcast_message() {
    let n1 = bi("1000003") * bi("1000033");
    let n2 = bi("1000037") * bi("1000039");
    let n3 = bi("1000081") * bi("1000099");
    let m = bi("987654321098"); // m < min(n_i) => m^3 < n1*n2*n3
    let pairs = vec![
        (m.modpow(&BigInt::from(3), &n1), n1),
        (m.modpow(&BigInt::from(3), &n2), n2),
        (m.modpow(&BigInt::from(3), &n3), n3),
    ];
    assert_eq!(hastad_crt_root_check(3, &pairs), Some(m));
}

#[test]
fn coppersmith_recovers_small_modular_root() {
    // Synthetic cubic congruence f(x) = (m0 + x)^3 - c == 0 (mod N)
    let n = bi("100000000000000000039") * bi("100000000000000000151");
    let m0 = bi("987654321098765432100000000");
    let secret_x = BigInt::from(1337);
    let c = (&m0 + &secret_x).modpow(&BigInt::from(3), &n);

    // f(x) = x^3 + 3*m0*x^2 + 3*m0^2*x + (m0^3 - c)
    let c0 = mod_norm(&(m0.pow(3) - &c), &n);
    let c1 = mod_norm(&(BigInt::from(3) * m0.pow(2)), &n);
    let c2 = mod_norm(&(BigInt::from(3) * &m0), &n);
    let c3 = BigInt::one();

    let roots = coppersmith_small_root(&n, &[c0, c1, c2, c3], &BigInt::from(4096), 2);
    assert!(
        roots.contains(&secret_x),
        "expected {secret_x} in Coppersmith roots {roots:?}"
    );
}

#[test]
fn bsgs_and_pollard_rho_find_discrete_logs() {
    let p = bi("104729");
    let g = BigInt::from(2);
    let secret = 54321u64;
    let h = g.modpow(&BigInt::from(secret), &p);

    let found_bsgs = bsgs_mod_p(&g, &h, &p, 104729).expect("bsgs should find dlog");
    assert_eq!(g.modpow(&BigInt::from(found_bsgs), &p), h);

    // Safe prime p = 2*q + 1: q = 10007, p = 20015? Use q = 100003, p = 200007 (not prime).
    // q = 50021, p = 100043 (prime!)
    let q_sub = bi("50021");
    let p_safe = bi("100043");
    let g_sub = BigInt::from(4); // quadratic residue => order q_sub
    let x_sub = BigInt::from(31337);
    let h_sub = g_sub.modpow(&x_sub, &p_safe);
    let found = pollard_rho_mod_p(&g_sub, &h_sub, &p_safe, &q_sub, 100_000);
    assert_eq!(found, Some(x_sub));
}

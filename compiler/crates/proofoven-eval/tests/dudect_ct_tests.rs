#![forbid(unsafe_code)]

//! Statistical constant-time verification suite implementing the
//! Reparaz–Balasch–Verbauwhede (`dudect`, DATE 2017) Welch's t-test methodology.
//!
//! Zero external dependencies beyond `proofoven_eval` and `std`.

use proofoven_eval::stdlib::crypto::{
    curve_generator, ec_scalar_mul, mlkem_decaps, mlkem_encaps_deterministic,
    mlkem_keygen_deterministic,
};
use proofoven_eval::stdlib::parse_raw_bigint;
use std::hint::black_box;
use std::time::Instant;

/// Standard `dudect` significance threshold (Reparaz et al., DATE 2017).
/// `|t| > 4.5` indicates statistically distinguishable timing distributions
/// (p < 10^-5 under the null hypothesis of equal means).
const DUDECT_T_THRESHOLD: f64 = 4.5;

/// Upper percentile retained during `dudect` tail cropping (discards top 5%
/// OS preemption / interrupt spikes using a pooled threshold).
const CROP_PERCENTILE: f64 = 0.95;

/// Modest retry budget for constant-time tests in case a noisy CI host
/// experiences a transient OS scheduling spike during one round.
const MAX_CT_ROUNDS: usize = 3;

/// Deterministic xorshift64 PRNG for randomly interleaving Class A and Class B
/// measurements on every iteration (eliminating drift and warm-up bias).
struct XorShift64 {
    state: u64,
}

impl XorShift64 {
    fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed },
        }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    #[inline]
    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

#[derive(Debug, Clone, Copy)]
struct DudectStats {
    t_stat: f64,
    mean_a_ns: f64,
    mean_b_ns: f64,
    n_a: usize,
    n_b: usize,
    crop_threshold_ns: u64,
}

/// Compute mean and sample variance via two-pass summation for numerical stability.
fn mean_and_var(samples: &[u64]) -> (f64, f64) {
    let n = samples.len();
    assert!(n >= 2, "need at least 2 samples per class for Welch's t-test");
    let mean = samples.iter().map(|&x| x as f64).sum::<f64>() / (n as f64);
    let var = samples
        .iter()
        .map(|&x| {
            let d = (x as f64) - mean;
            d * d
        })
        .sum::<f64>()
        / ((n - 1) as f64);
    (mean, var)
}

/// Run a single `dudect` measurement round:
/// 1. Warm-up both classes interleaved.
/// 2. Randomly interleave `total_samples` measurements of Class A vs Class B.
/// 3. Crop both classes at the pooled `CROP_PERCENTILE` threshold.
/// 4. Compute Welch's t-statistic:
///    `t = (mean_a - mean_b) / sqrt(var_a / n_a + var_b / n_b)`.
fn run_dudect_round<FA, FB>(
    seed: u64,
    warmup_iters: usize,
    total_samples: usize,
    mut class_a: FA,
    mut class_b: FB,
) -> DudectStats
where
    FA: FnMut(),
    FB: FnMut(),
{
    let mut rng = XorShift64::new(seed);

    // Warm-up phase (interleaved to prime instruction/data caches and branch predictors).
    for _ in 0..warmup_iters {
        if rng.next_bool() {
            class_a();
        } else {
            class_b();
        }
    }

    // Measurement phase with randomized per-iteration class selection.
    let mut raw_a = Vec::with_capacity(total_samples / 2 + 64);
    let mut raw_b = Vec::with_capacity(total_samples / 2 + 64);
    for _ in 0..total_samples {
        if rng.next_bool() {
            let t0 = Instant::now();
            class_a();
            let dt = t0.elapsed().as_nanos() as u64;
            raw_a.push(dt);
        } else {
            let t0 = Instant::now();
            class_b();
            let dt = t0.elapsed().as_nanos() as u64;
            raw_b.push(dt);
        }
    }

    // Pooled percentile cropping threshold (unbiased under the null hypothesis).
    let mut pooled = Vec::with_capacity(raw_a.len() + raw_b.len());
    pooled.extend_from_slice(&raw_a);
    pooled.extend_from_slice(&raw_b);
    pooled.sort_unstable();
    let idx = (((pooled.len() - 1) as f64) * CROP_PERCENTILE).round() as usize;
    let crop_threshold_ns = pooled[idx.min(pooled.len() - 1)];

    let cropped_a: Vec<u64> = raw_a
        .into_iter()
        .filter(|&x| x <= crop_threshold_ns)
        .collect();
    let cropped_b: Vec<u64> = raw_b
        .into_iter()
        .filter(|&x| x <= crop_threshold_ns)
        .collect();

    let (mean_a_ns, var_a) = mean_and_var(&cropped_a);
    let (mean_b_ns, var_b) = mean_and_var(&cropped_b);
    let n_a = cropped_a.len();
    let n_b = cropped_b.len();

    let denom = (var_a / (n_a as f64) + var_b / (n_b as f64)).sqrt();
    let t_stat = if denom == 0.0 {
        if (mean_a_ns - mean_b_ns).abs() == 0.0 {
            0.0
        } else {
            f64::INFINITY
        }
    } else {
        (mean_a_ns - mean_b_ns) / denom
    };

    DudectStats {
        t_stat,
        mean_a_ns,
        mean_b_ns,
        n_a,
        n_b,
        crop_threshold_ns,
    }
}

/// Assert that a constant-time primitive exhibits no statistically significant
/// timing difference (`|t| < 4.5`), allowing up to `MAX_CT_ROUNDS` rounds in
/// case of a transient OS scheduling disturbance.
fn assert_constant_time<FA, FB>(
    label: &str,
    base_seed: u64,
    warmup_iters: usize,
    total_samples: usize,
    mut class_a: FA,
    mut class_b: FB,
) -> DudectStats
where
    FA: FnMut(),
    FB: FnMut(),
{
    let mut last_stats = None;
    for round in 0..MAX_CT_ROUNDS {
        let seed = base_seed.wrapping_add((round as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let stats = run_dudect_round(seed, warmup_iters, total_samples, &mut class_a, &mut class_b);
        eprintln!(
            "[dudect] {label} (round {}/{}): t = {:+.3} (|t| < {:.1}), mean_a = {:.1} ns (n={}), mean_b = {:.1} ns (n={}), p95_crop = {} ns",
            round + 1,
            MAX_CT_ROUNDS,
            stats.t_stat,
            DUDECT_T_THRESHOLD,
            stats.mean_a_ns,
            stats.n_a,
            stats.mean_b_ns,
            stats.n_b,
            stats.crop_threshold_ns,
        );
        if stats.t_stat.abs() < DUDECT_T_THRESHOLD {
            return stats;
        }
        last_stats = Some(stats);
    }

    let stats = last_stats.unwrap();
    panic!(
        "dudect FAILED for {label}: |t| = {:.3} >= {:.1} across all {} rounds (mean_a = {:.1} ns, mean_b = {:.1} ns)",
        stats.t_stat.abs(),
        DUDECT_T_THRESHOLD,
        MAX_CT_ROUNDS,
        stats.mean_a_ns,
        stats.mean_b_ns,
    );
}

/// Deliberately non-constant-time early-exit byte comparison used as a positive
/// control to prove the `dudect` harness reliably detects real timing leaks.
#[inline(never)]
fn leaky_early_exit_compare(a: &[u8], b: &[u8]) -> bool {
    let len = a.len().min(b.len());
    for i in 0..len {
        if black_box(a[i]) != black_box(b[i]) {
            return false;
        }
    }
    a.len() == b.len()
}

#[test]
fn test_dudect_positive_control_detects_leak() {
    let secret = vec![0xA5u8; 4096];
    let mut mismatch_first = secret.clone();
    mismatch_first[0] ^= 0x01;
    let exact_match = secret.clone();

    // Positive control MUST exceed |t| > 4.5 on the very first run (no retries).
    let stats = run_dudect_round(
        0xD0DE_C701_0000_0001,
        200,
        4_000,
        || {
            let eq = leaky_early_exit_compare(black_box(&secret), black_box(&mismatch_first));
            black_box(eq);
        },
        || {
            let eq = leaky_early_exit_compare(black_box(&secret), black_box(&exact_match));
            black_box(eq);
        },
    );

    eprintln!(
        "[dudect] positive_control (leaky_early_exit_compare): t = {:+.3} (MUST satisfy |t| > {:.1}), mean_a = {:.1} ns (n={}), mean_b = {:.1} ns (n={}), p95_crop = {} ns",
        stats.t_stat,
        DUDECT_T_THRESHOLD,
        stats.mean_a_ns,
        stats.n_a,
        stats.mean_b_ns,
        stats.n_b,
        stats.crop_threshold_ns,
    );

    assert!(
        stats.t_stat.abs() > DUDECT_T_THRESHOLD,
        "positive control failed to detect deliberate timing leak: |t| = {:.3} <= {:.1}",
        stats.t_stat.abs(),
        DUDECT_T_THRESHOLD
    );
}

#[test]
fn test_dudect_p256_scalar_mul() {
    let g = curve_generator("P256");
    // Both scalars have 4 u64 limbs and are strictly < P-256 order, while
    // contrasting extreme Hamming weights: 2 bits set vs 255 bits set.
    let low_hw =
        parse_raw_bigint("0x8000000000000000000000000000000000000000000000000000000000000001")
            .unwrap();
    let high_hw =
        parse_raw_bigint("0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff")
            .unwrap();

    // Sanity check both scalar multiplications succeed and differ.
    let p_low = ec_scalar_mul(&g, &low_hw).expect("P256 low-HW scalar mul");
    let p_high = ec_scalar_mul(&g, &high_hw).expect("P256 high-HW scalar mul");
    assert_ne!(p_low, p_high);

    assert_constant_time(
        "p256_scalar_mul (HW=2 vs HW=255)",
        0xD0DE_C702_0000_0002,
        128,
        4_000,
        || {
            let pt = ec_scalar_mul(black_box(&g), black_box(&low_hw)).unwrap();
            black_box(pt);
        },
        || {
            let pt = ec_scalar_mul(black_box(&g), black_box(&high_hw)).unwrap();
            black_box(pt);
        },
    );
}

#[test]
fn test_dudect_ristretto255_scalar_mul() {
    let b = curve_generator("Ristretto255");
    // Both scalars have 4 u64 limbs and are strictly < Ed25519/Ristretto255 order l,
    // contrasting extreme Hamming weights: 2 bits set vs 252 bits set.
    let low_hw =
        parse_raw_bigint("0x0800000000000000000000000000000000000000000000000000000000000001")
            .unwrap();
    let high_hw =
        parse_raw_bigint("0x0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff")
            .unwrap();

    let p_low = ec_scalar_mul(&b, &low_hw).expect("Ristretto255 low-HW scalar mul");
    let p_high = ec_scalar_mul(&b, &high_hw).expect("Ristretto255 high-HW scalar mul");
    assert_ne!(p_low, p_high);

    assert_constant_time(
        "ristretto255_scalar_mul (HW=2 vs HW=252)",
        0xD0DE_C703_0000_0003,
        128,
        4_000,
        || {
            let pt = ec_scalar_mul(black_box(&b), black_box(&low_hw)).unwrap();
            black_box(pt);
        },
        || {
            let pt = ec_scalar_mul(black_box(&b), black_box(&high_hw)).unwrap();
            black_box(pt);
        },
    );
}

#[test]
fn test_dudect_mlkem_decaps_implicit_rejection() {
    let d = [0x11u8; 32];
    let z = [0x22u8; 32];
    let m = [0x33u8; 32];

    let (pk, sk) = mlkem_keygen_deterministic(768, &d, &z).expect("ML-KEM-768 keygen");
    let (ct_valid, ss_valid) =
        mlkem_encaps_deterministic(&pk, &m).expect("ML-KEM-768 encaps");

    let mut ct_tampered = ct_valid.clone();
    ct_tampered[0] ^= 0x01;
    let mid = ct_tampered.len() / 2;
    ct_tampered[mid] ^= 0x80;

    // Verify valid decapsulation recovers ss_valid and tampered ciphertext triggers
    // constant-time implicit rejection (different 32-byte shared secret, no error).
    let dec_valid = mlkem_decaps(&sk, &ct_valid).expect("ML-KEM-768 valid decaps");
    let dec_tampered = mlkem_decaps(&sk, &ct_tampered).expect("ML-KEM-768 implicit rejection");
    assert_eq!(dec_valid, ss_valid);
    assert_eq!(dec_tampered.len(), 32);
    assert_ne!(dec_tampered, ss_valid);

    assert_constant_time(
        "mlkem768_decaps (valid vs tampered implicit rejection)",
        0xD0DE_C704_0000_0004,
        80,
        2_000,
        || {
            let ss = mlkem_decaps(black_box(&sk), black_box(&ct_valid)).unwrap();
            black_box(ss);
        },
        || {
            let ss = mlkem_decaps(black_box(&sk), black_box(&ct_tampered)).unwrap();
            black_box(ss);
        },
    );
}

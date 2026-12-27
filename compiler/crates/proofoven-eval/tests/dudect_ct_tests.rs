#![forbid(unsafe_code)]

//! Statistical constant-time verification suite implementing the
//! Reparaz–Balasch–Verbauwhede (`dudect`, DATE 2017) Welch's t-test methodology.
//!
//! Covers:
//! - Mandatory positive control (deliberately leaky early-exit compare, `|t| > 20.0`)
//! - Asymmetric & post-quantum primitives: `P256`, `Ristretto255`, `MLKEM-768`
//! - Symmetric & AEAD primitives: `AES_GCM`, `ChaCha20_Poly1305`, `SPECK`, `Ascon`
//! - Branchless RSA-OAEP unpadding path (`ct_audit_rsa_oaep_unpad`)
//!
//! Zero external dependencies beyond `proofoven_eval` and `std`.

use proofoven_eval::ct_audit::{
    ct_audit_aes_gcm_encrypt, ct_audit_ascon_aead_encrypt, ct_audit_chacha20_poly1305_encrypt,
    ct_audit_mlkem768_decaps, ct_audit_p256_scalar_mul, ct_audit_ristretto255_scalar_mul,
    ct_audit_rsa_oaep_unpad, ct_audit_speck128_encrypt,
};
use proofoven_eval::stdlib::crypto::{
    curve_generator, mlkem_encaps_deterministic, mlkem_keygen_deterministic,
};
use proofoven_eval::stdlib::parse_raw_bigint;
use proofoven_eval::stdlib::pk_sym_extra::mgf1_sha256;
use sha2::{Digest, Sha256};
use std::hint::black_box;
use std::time::Instant;

/// Standard `dudect` significance threshold (Reparaz et al., DATE 2017).
/// `|t| > 4.5` indicates statistically distinguishable timing distributions
/// (p < 10^-5 under the null hypothesis of equal means).
const DUDECT_T_THRESHOLD: f64 = 4.5;

/// Minimum Welch's |t| required on the deliberately leaky positive control to prove
/// the statistical harness reliably detects real timing side channels.
const DUDECT_LEAKY_CONTROL_MIN_T: f64 = 20.0;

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
            state: if seed == 0 {
                0x9E37_79B9_7F4A_7C15
            } else {
                seed
            },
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

    // Positive control MUST exceed |t| > 20.0 on the very first run (no retries).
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
        DUDECT_LEAKY_CONTROL_MIN_T,
        stats.mean_a_ns,
        stats.n_a,
        stats.mean_b_ns,
        stats.n_b,
        stats.crop_threshold_ns,
    );

    assert!(
        stats.t_stat.abs() > DUDECT_LEAKY_CONTROL_MIN_T,
        "positive control failed to detect deliberate timing leak with strong confidence: |t| = {:.3} <= {:.1}",
        stats.t_stat.abs(),
        DUDECT_LEAKY_CONTROL_MIN_T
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

    let p_low = ct_audit_p256_scalar_mul(&g, &low_hw).expect("P256 low-HW scalar mul");
    let p_high = ct_audit_p256_scalar_mul(&g, &high_hw).expect("P256 high-HW scalar mul");
    assert_ne!(p_low, p_high);

    assert_constant_time(
        "p256_scalar_mul (HW=2 vs HW=255)",
        0xD0DE_C702_0000_0002,
        128,
        4_000,
        || {
            let pt = ct_audit_p256_scalar_mul(black_box(&g), black_box(&low_hw)).unwrap();
            black_box(pt);
        },
        || {
            let pt = ct_audit_p256_scalar_mul(black_box(&g), black_box(&high_hw)).unwrap();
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

    let p_low = ct_audit_ristretto255_scalar_mul(&b, &low_hw)
        .expect("Ristretto255 low-HW scalar mul");
    let p_high = ct_audit_ristretto255_scalar_mul(&b, &high_hw)
        .expect("Ristretto255 high-HW scalar mul");
    assert_ne!(p_low, p_high);

    assert_constant_time(
        "ristretto255_scalar_mul (HW=2 vs HW=252)",
        0xD0DE_C703_0000_0003,
        128,
        4_000,
        || {
            let pt =
                ct_audit_ristretto255_scalar_mul(black_box(&b), black_box(&low_hw)).unwrap();
            black_box(pt);
        },
        || {
            let pt =
                ct_audit_ristretto255_scalar_mul(black_box(&b), black_box(&high_hw)).unwrap();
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

    let dec_valid = ct_audit_mlkem768_decaps(&sk, &ct_valid).expect("ML-KEM-768 valid decaps");
    let dec_tampered =
        ct_audit_mlkem768_decaps(&sk, &ct_tampered).expect("ML-KEM-768 implicit rejection");
    assert_eq!(dec_valid, ss_valid);
    assert_eq!(dec_tampered.len(), 32);
    assert_ne!(dec_tampered, ss_valid);

    assert_constant_time(
        "mlkem768_decaps (valid vs tampered implicit rejection)",
        0xD0DE_C704_0000_0004,
        80,
        2_000,
        || {
            let ss = ct_audit_mlkem768_decaps(black_box(&sk), black_box(&ct_valid)).unwrap();
            black_box(ss);
        },
        || {
            let ss = ct_audit_mlkem768_decaps(black_box(&sk), black_box(&ct_tampered)).unwrap();
            black_box(ss);
        },
    );
}

#[test]
fn test_dudect_aes_gcm_encrypt() {
    let key_zero = [0x00u8; 16];
    let key_ones = [0xFFu8; 16];
    let nonce = [0x42u8; 12];
    let aad = [0x13u8; 32];
    let pt_zero = [0x00u8; 256];
    let pt_ones = [0xFFu8; 256];

    let (ct_a, tag_a) = ct_audit_aes_gcm_encrypt(&key_zero, &nonce, &aad, &pt_zero).unwrap();
    let (ct_b, tag_b) = ct_audit_aes_gcm_encrypt(&key_ones, &nonce, &aad, &pt_ones).unwrap();
    assert_ne!(ct_a, ct_b);
    assert_ne!(tag_a, tag_b);

    assert_constant_time(
        "aes_gcm_encrypt (HW=0 vs HW=max key/pt, 256B x4)",
        0xD0DE_C705_0000_0005,
        128,
        4_000,
        || {
            for _ in 0..4 {
                let res = ct_audit_aes_gcm_encrypt(
                    black_box(&key_zero),
                    black_box(&nonce),
                    black_box(&aad),
                    black_box(&pt_zero),
                )
                .unwrap();
                black_box(res);
            }
        },
        || {
            for _ in 0..4 {
                let res = ct_audit_aes_gcm_encrypt(
                    black_box(&key_ones),
                    black_box(&nonce),
                    black_box(&aad),
                    black_box(&pt_ones),
                )
                .unwrap();
                black_box(res);
            }
        },
    );
}

#[test]
fn test_dudect_chacha20_poly1305_encrypt() {
    let key_zero = [0x00u8; 32];
    let key_ones = [0xFFu8; 32];
    let nonce = [0x24u8; 12];
    let aad = [0x37u8; 32];
    let pt_zero = [0x00u8; 256];
    let pt_ones = [0xFFu8; 256];

    let (ct_a, tag_a) =
        ct_audit_chacha20_poly1305_encrypt(&key_zero, &nonce, &aad, &pt_zero).unwrap();
    let (ct_b, tag_b) =
        ct_audit_chacha20_poly1305_encrypt(&key_ones, &nonce, &aad, &pt_ones).unwrap();
    assert_ne!(ct_a, ct_b);
    assert_ne!(tag_a, tag_b);

    assert_constant_time(
        "chacha20_poly1305_encrypt (HW=0 vs HW=max key/pt, 256B x4)",
        0xD0DE_C706_0000_0006,
        128,
        4_000,
        || {
            for _ in 0..4 {
                let res = ct_audit_chacha20_poly1305_encrypt(
                    black_box(&key_zero),
                    black_box(&nonce),
                    black_box(&aad),
                    black_box(&pt_zero),
                )
                .unwrap();
                black_box(res);
            }
        },
        || {
            for _ in 0..4 {
                let res = ct_audit_chacha20_poly1305_encrypt(
                    black_box(&key_ones),
                    black_box(&nonce),
                    black_box(&aad),
                    black_box(&pt_ones),
                )
                .unwrap();
                black_box(res);
            }
        },
    );
}

#[test]
fn test_dudect_speck128_encrypt() {
    let key_zero = [0x00u8; 16];
    let key_ones = [0xFFu8; 16];
    let pt_zero = [0x00u8; 16];
    let pt_ones = [0xFFu8; 16];

    let ct_a = ct_audit_speck128_encrypt(&key_zero, &pt_zero);
    let ct_b = ct_audit_speck128_encrypt(&key_ones, &pt_ones);
    assert_ne!(ct_a, ct_b);

    assert_constant_time(
        "speck128_encrypt (HW=0 vs HW=max key/block, x64 batch)",
        0xD0DE_C707_0000_0007,
        200,
        4_000,
        || {
            let mut blk = pt_zero;
            for _ in 0..64 {
                blk = ct_audit_speck128_encrypt(black_box(&key_zero), black_box(&blk));
            }
            black_box(blk);
        },
        || {
            let mut blk = pt_ones;
            for _ in 0..64 {
                blk = ct_audit_speck128_encrypt(black_box(&key_ones), black_box(&blk));
            }
            black_box(blk);
        },
    );
}

#[test]
fn test_dudect_ascon_aead_encrypt() {
    let key_zero = [0x00u8; 16];
    let key_ones = [0xFFu8; 16];
    let nonce = [0x5Au8; 16];
    let aad = [0x21u8; 32];
    let pt_zero = [0x00u8; 256];
    let pt_ones = [0xFFu8; 256];

    let (ct_a, tag_a) = ct_audit_ascon_aead_encrypt(&key_zero, &nonce, &aad, &pt_zero);
    let (ct_b, tag_b) = ct_audit_ascon_aead_encrypt(&key_ones, &nonce, &aad, &pt_ones);
    assert_ne!(ct_a, ct_b);
    assert_ne!(tag_a, tag_b);

    assert_constant_time(
        "ascon_aead128_encrypt (HW=0 vs HW=max key/pt, 256B x8)",
        0xD0DE_C708_0000_0008,
        128,
        4_000,
        || {
            for _ in 0..8 {
                let res = ct_audit_ascon_aead_encrypt(
                    black_box(&key_zero),
                    black_box(&nonce),
                    black_box(&aad),
                    black_box(&pt_zero),
                );
                black_box(res);
            }
        },
        || {
            for _ in 0..8 {
                let res = ct_audit_ascon_aead_encrypt(
                    black_box(&key_ones),
                    black_box(&nonce),
                    black_box(&aad),
                    black_box(&pt_ones),
                );
                black_box(res);
            }
        },
    );
}

#[test]
fn test_dudect_rsa_oaep_unpad() {
    // Construct a valid 128-byte (1024-bit) RFC 8017 OAEP-SHA256 encoded message `em_valid`
    // and a corrupted `em_invalid` (bad Y byte, bad lHash, and bad PS).
    const K: usize = 128;
    const H_LEN: usize = 32;
    let label = b"proofoven-oaep-audit";
    let msg = b"secret-payload-32-bytes-01234567";
    let seed = [0x5Cu8; H_LEN];

    let l_hash: [u8; H_LEN] = Sha256::digest(label).into();
    let db_len = K - H_LEN - 1;
    let ps_len = db_len - H_LEN - 1 - msg.len();

    let mut db = Vec::with_capacity(db_len);
    db.extend_from_slice(&l_hash);
    db.resize(H_LEN + ps_len, 0u8);
    db.push(0x01);
    db.extend_from_slice(msg);

    let db_mask = mgf1_sha256(&seed, db_len);
    let mut masked_db = vec![0u8; db_len];
    for i in 0..db_len {
        masked_db[i] = db[i] ^ db_mask[i];
    }
    let seed_mask = mgf1_sha256(&masked_db, H_LEN);
    let mut masked_seed = [0u8; H_LEN];
    for i in 0..H_LEN {
        masked_seed[i] = seed[i] ^ seed_mask[i];
    }

    let mut em_valid = Vec::with_capacity(K);
    em_valid.push(0x00);
    em_valid.extend_from_slice(&masked_seed);
    em_valid.extend_from_slice(&masked_db);

    let mut em_invalid = em_valid.clone();
    em_invalid[0] = 0x01; // Bad leading Y byte
    em_invalid[1 + H_LEN] ^= 0xFF; // Corrupts masked_db -> invalid lHash + PS

    let (valid_a, sep_a, db_a) = ct_audit_rsa_oaep_unpad(&em_valid, label);
    let (valid_b, _, _) = ct_audit_rsa_oaep_unpad(&em_invalid, label);
    assert_eq!(valid_a, 1);
    assert_eq!(&db_a[sep_a + 1..], msg);
    assert_eq!(valid_b, 0);

    assert_constant_time(
        "rsa_oaep_unpad (valid vs corrupted OAEP padding, x8)",
        0xD0DE_C709_0000_0009,
        128,
        4_000,
        || {
            for _ in 0..8 {
                let res = ct_audit_rsa_oaep_unpad(black_box(&em_valid), black_box(label));
                black_box(res);
            }
        },
        || {
            for _ in 0..8 {
                let res = ct_audit_rsa_oaep_unpad(black_box(&em_invalid), black_box(label));
                black_box(res);
            }
        },
    );
}

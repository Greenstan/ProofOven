//! Tier-A Parallel Batch Kernels (100% safe Rust + `rayon`).
//!
//! Provides deterministic, multi-core parallel cryptographic acceleration kernels:
//! - Exact Number Theoretic Transform (`ntt_3329` / `intt_3329`) over Z_3329
//! - Domain-separated parallel BLAKE3 binary Merkle tree (`merkle_root_blake3`)
//! - Parallel fixed-base elliptic-curve batch scalar multiplication (`batch_ec_mul_p256`, `batch_ec_mul_ristretto`)
//!
//! All kernels accept a `device` selector (`"auto" | "cpu" | "gpu"`). When `"gpu"` is requested
//! without an active GPU adapter, a structured `W_GPU_FALLBACK_CPU` warning is produced while
//! computing bit-for-bit identical output on the deterministic `rayon` CPU backend.

use crate::stdlib::crypto::{curve_generator, ec_scalar_mul};
use crate::value::Value;
use num_bigint::BigInt;
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// ML-KEM / Kyber NTT prime modulus q = 3329 (q - 1 = 256 * 13).
pub const NTT_Q: i64 = 3329;

/// Structured warning emitted when `--device gpu` is requested without an active GPU adapter.
pub const GPU_FALLBACK_WARNING: &str =
    "W_GPU_FALLBACK_CPU: no GPU adapter active; executed deterministically on parallel CPU rayon backend";

/// Check `device` hint and return the structured GPU-to-CPU fallback warning if `"gpu"` was requested.
pub fn device_fallback_warning(device: &str) -> Option<String> {
    if device.trim().eq_ignore_ascii_case("gpu") {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    }
}

#[inline]
fn norm_q(x: i64) -> i64 {
    let r = x % NTT_Q;
    if r < 0 { r + NTT_Q } else { r }
}

/// Fast modular exponentiation in Z_3329.
pub fn mod_pow_3329(base: i64, mut exp: u64) -> i64 {
    let mut b = norm_q(base);
    let mut acc = 1i64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * b) % NTT_Q;
        }
        b = (b * b) % NTT_Q;
        exp >>= 1;
    }
    acc
}

/// Primitive 256-th root of unity in Z_3329: zeta_256 = 17^13 mod 3329.
/// Satisfies zeta_256^128 == -1 (mod 3329) and zeta_256^256 == 1 (mod 3329).
#[inline]
pub fn zeta_256() -> i64 {
    mod_pow_3329(17, 13)
}

fn validate_ntt_len(n: usize) -> Result<(), String> {
    if matches!(n, 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256) {
        Ok(())
    } else {
        Err(format!(
            "ntt_3329 requires power-of-2 length in {{2, 4, 8, 16, 32, 64, 128, 256}}, got {n}"
        ))
    }
}

fn ntt_core_3329(input: &[i64], root: i64) -> Vec<i64> {
    let n = input.len();
    let log_n = n.trailing_zeros();

    // Bit-reversal permutation + reduction into [0, 3329).
    let mut a = vec![0i64; n];
    for (i, &val) in input.iter().enumerate() {
        let rev = i.reverse_bits() >> (usize::BITS - log_n);
        a[rev] = norm_q(val);
    }

    // Iterative radix-2 Cooley-Tukey DIT butterflies.
    let mut len = 2usize;
    while len <= n {
        let half = len / 2;
        let wlen = mod_pow_3329(root, (n / len) as u64);
        let mut twiddles = Vec::with_capacity(half);
        let mut w = 1i64;
        for _ in 0..half {
            twiddles.push(w);
            w = (w * wlen) % NTT_Q;
        }

        #[cfg(feature = "parallel")]
        let iter = a.par_chunks_mut(len);
        #[cfg(not(feature = "parallel"))]
        let iter = a.chunks_mut(len);
        iter.for_each(|chunk| {
            for j in 0..half {
                let u = chunk[j];
                let v = (chunk[j + half] * twiddles[j]) % NTT_Q;
                let sum = u + v;
                chunk[j] = if sum >= NTT_Q { sum - NTT_Q } else { sum };
                let diff = u - v;
                chunk[j + half] = if diff < 0 { diff + NTT_Q } else { diff };
            }
        });

        len <<= 1;
    }

    a
}

/// Forward Number Theoretic Transform over Z_3329 for power-of-2 length n in {2..=256}.
pub fn ntt_3329(coeffs: &[i64]) -> Result<Vec<i64>, String> {
    validate_ntt_len(coeffs.len())?;
    let n = coeffs.len();
    let omega = mod_pow_3329(zeta_256(), (256 / n) as u64);
    Ok(ntt_core_3329(coeffs, omega))
}

/// Inverse Number Theoretic Transform over Z_3329 for power-of-2 length n in {2..=256}.
/// Satisfies `intt_3329(&ntt_3329(&a)?)? == a mod 3329`.
pub fn intt_3329(evals: &[i64]) -> Result<Vec<i64>, String> {
    validate_ntt_len(evals.len())?;
    let n = evals.len();
    let omega = mod_pow_3329(zeta_256(), (256 / n) as u64);
    let omega_inv = mod_pow_3329(omega, (n - 1) as u64);
    let mut out = ntt_core_3329(evals, omega_inv);
    let n_inv = mod_pow_3329(n as i64, (NTT_Q - 2) as u64);
    #[cfg(feature = "parallel")]
    let out_iter = out.par_iter_mut();
    #[cfg(not(feature = "parallel"))]
    let out_iter = out.iter_mut();
    out_iter.for_each(|x| {
        *x = (*x * n_inv) % NTT_Q;
    });
    Ok(out)
}

/// Device-aware forward NTT over Z_3329 returning `(result, optional_gpu_fallback_warning)`.
pub fn ntt_3329_with_device(
    coeffs: &[i64],
    device: &str,
) -> Result<(Vec<i64>, Option<String>), String> {
    let warning = device_fallback_warning(device);
    let out = ntt_3329(coeffs)?;
    Ok((out, warning))
}

/// Device-aware inverse NTT over Z_3329 returning `(result, optional_gpu_fallback_warning)`.
pub fn intt_3329_with_device(
    evals: &[i64],
    device: &str,
) -> Result<(Vec<i64>, Option<String>), String> {
    let warning = device_fallback_warning(device);
    let out = intt_3329(evals)?;
    Ok((out, warning))
}

/// Parallel `rayon` binary Merkle root over BLAKE3.
///
/// - Empty leaves -> `blake3::hash(b"")`
/// - Leaf hash    -> `blake3(0x00 || leaf)`
/// - Parent hash  -> `blake3(0x01 || left || right)` (duplicates odd trailing node)
pub fn merkle_root_blake3(leaves: &[Vec<u8>]) -> Vec<u8> {
    if leaves.is_empty() {
        return blake3::hash(b"").as_bytes().to_vec();
    }

    #[cfg(feature = "parallel")]
    let leaf_iter = leaves.par_iter();
    #[cfg(not(feature = "parallel"))]
    let leaf_iter = leaves.iter();
    let mut level: Vec<[u8; 32]> = leaf_iter
        .map(|leaf| {
            let mut h = blake3::Hasher::new();
            h.update(&[0x00]);
            h.update(leaf);
            *h.finalize().as_bytes()
        })
        .collect();

    while level.len() > 1 {
        if level.len() % 2 == 1 {
            let last = *level.last().expect("non-empty Merkle level");
            level.push(last);
        }
        #[cfg(feature = "parallel")]
        let pair_iter = level.par_chunks_exact(2);
        #[cfg(not(feature = "parallel"))]
        let pair_iter = level.chunks_exact(2);
        level = pair_iter
            .map(|pair| {
                let mut h = blake3::Hasher::new();
                h.update(&[0x01]);
                h.update(&pair[0]);
                h.update(&pair[1]);
                *h.finalize().as_bytes()
            })
            .collect();
    }

    level[0].to_vec()
}

/// Device-aware parallel BLAKE3 Merkle root returning `(root, optional_gpu_fallback_warning)`.
pub fn merkle_root_blake3_with_device(
    leaves: &[Vec<u8>],
    device: &str,
) -> (Vec<u8>, Option<String>) {
    let warning = device_fallback_warning(device);
    (merkle_root_blake3(leaves), warning)
}

/// Parallel fixed-base P-256 batch scalar multiplication `[k_i * P256.G]` using `rayon`.
pub fn batch_ec_mul_p256(scalars: &[BigInt]) -> Vec<Value> {
    let g = curve_generator("P256");
    #[cfg(feature = "parallel")]
    let sc_iter = scalars.par_iter();
    #[cfg(not(feature = "parallel"))]
    let sc_iter = scalars.iter();
    sc_iter
        .map(|s| ec_scalar_mul(&g, s).expect("P256 generator scalar mul must succeed"))
        .collect()
}

/// Device-aware parallel P-256 batch scalar multiplication.
pub fn batch_ec_mul_p256_with_device(
    scalars: &[BigInt],
    device: &str,
) -> (Vec<Value>, Option<String>) {
    let warning = device_fallback_warning(device);
    (batch_ec_mul_p256(scalars), warning)
}

/// Parallel fixed-base Ristretto255 batch scalar multiplication `[k_i * Ristretto255.G]` using `rayon`.
pub fn batch_ec_mul_ristretto(scalars: &[BigInt]) -> Vec<Value> {
    let g = curve_generator("Ristretto255");
    #[cfg(feature = "parallel")]
    let sc_iter = scalars.par_iter();
    #[cfg(not(feature = "parallel"))]
    let sc_iter = scalars.iter();
    sc_iter
        .map(|s| ec_scalar_mul(&g, s).expect("Ristretto255 generator scalar mul must succeed"))
        .collect()
}

/// Device-aware parallel Ristretto255 batch scalar multiplication.
pub fn batch_ec_mul_ristretto_with_device(
    scalars: &[BigInt],
    device: &str,
) -> (Vec<Value>, Option<String>) {
    let warning = device_fallback_warning(device);
    (batch_ec_mul_ristretto(scalars), warning)
}

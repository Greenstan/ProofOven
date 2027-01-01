//! Tier-A Parallel SIMD & GPU Compute Kernels (100% `#![forbid(unsafe_code)]`).
//!
//! Provides deterministic cryptographic acceleration kernels across three tiers:
//! 1. **Safe `pulp` SIMD Kernels** (always enabled, native AVX2/AVX-512/NEON and WASM/Scalar):
//!    - `simd_xor_bytes`: SIMD-vectorized bytewise XOR with tail handling
//!    - `simd_batch_add_mod3329` / `simd_batch_sub_mod3329`: branchless constant-time
//!      SIMD mod-3329 arithmetic for ML-KEM / Kyber NTT workloads
//!    - `simd_bitslice_aes_sbox_batch`: constant-time Boyar–Peralta bitsliced AES S-box
//!      over SIMD `u64s` vectors (64×lane parallel, zero table lookups)
//!    - `simd_walsh_hadamard_u32`: SIMD-accelerated Fast Walsh–Hadamard Transform for LAT/DDT sweeps
//!    - `simd_arch_name`: active `pulp` runtime dispatch architecture name
//! 2. **Parallel `rayon` CPU Kernels** (gated by `feature = "parallel"`):
//!    - Exact Number Theoretic Transform (`ntt_3329` / `intt_3329`) over Z_3329
//!    - Domain-separated parallel BLAKE3 binary Merkle tree (`merkle_root_blake3`)
//!    - Parallel fixed-base elliptic-curve batch scalar multiplication (`batch_ec_mul_p256`, `batch_ec_mul_ristretto`)
//! 3. **Real `wgpu` Tier-A GPU Compute Backend** (opt-in `feature = "gpu-wgpu"`):
//!    - Real WGSL compute shaders (`BATCH_XOR_WGSL`, `NTT_STAGE_MOD3329_WGSL`,
//!      `NTT_BUTTERFLY_MOD3329_WGSL`, `BATCH_ADD_MOD3329_WGSL`, `MERKLE_PAIR_HASH_WGSL`)
//!    - `WgpuDeviceContext` (`WgpuBackend`) probing hardware then software fallback adapters
//!    - `validate_wgsl_shader` parsing, validating, and SPIR-V lowering via `naga`
//!    - Unified `KernelConfig` / `DeviceMode` / `KernelOutcome` contract with structured
//!      `W_GPU_FALLBACK_CPU` fallback when no GPU adapter is active.

mod config;
mod cpu_kernels;
mod dispatch;
mod shaders;
mod simd;
mod simd_aes;
#[cfg(feature = "gpu-wgpu")]
mod wgpu_backend;

pub use config::{
    device_fallback_warning, wgpu_feature_enabled, DeviceMode, ExecutionBackend, KernelConfig,
    KernelOutcome, GPU_FALLBACK_WARNING, NTT_Q, NTT_Q_U16,
};
pub use cpu_kernels::{
    batch_ec_mul_p256, batch_ec_mul_p256_with_device, batch_ec_mul_ristretto,
    batch_ec_mul_ristretto_with_device, intt_3329, intt_3329_with_device, merkle_root_blake3,
    merkle_root_blake3_with_device, mod_pow_3329, ntt_3329, ntt_3329_with_device, zeta_256,
};
pub use dispatch::{
    batch_add_mod3329, batch_aes_sbox_sweep, batch_arx_qr_sweep, batch_xor, intt_mod3329,
    ntt_mod3329,
};
pub use shaders::{
    AES_SBOX_SWEEP_WGSL, ARX_CHACHA_QR_SWEEP_WGSL, BATCH_ADD_MOD3329_WGSL, BATCH_XOR_WGSL,
    MERKLE_PAIR_HASH_WGSL, NTT_BUTTERFLY_MOD3329_WGSL, NTT_STAGE_MOD3329_WGSL,
};
pub use simd::{
    simd_arch_name, simd_arx_chacha_qr_sweep, simd_batch_add_mod3329, simd_batch_sub_mod3329,
    simd_walsh_hadamard_u32, simd_xor_bytes,
};
pub use simd_aes::simd_bitslice_aes_sbox_batch;
#[cfg(feature = "gpu-wgpu")]
pub use wgpu_backend::{validate_wgsl_shader, WgpuBackend, WgpuDeviceContext, WgpuError};

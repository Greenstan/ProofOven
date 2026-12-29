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

use crate::stdlib::crypto::{curve_generator, ec_scalar_mul};
use crate::value::Value;
use num_bigint::BigInt;
use pulp::{Arch, Scalar, Simd, WithSimd};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// ML-KEM / Kyber NTT prime modulus q = 3329 (q - 1 = 256 * 13).
pub const NTT_Q: i64 = 3329;

/// ML-KEM / Kyber NTT prime modulus as `u16`.
pub const NTT_Q_U16: u16 = 3329;

/// Structured warning emitted when `--device gpu` is requested without an active GPU adapter.
pub const GPU_FALLBACK_WARNING: &str =
    "W_GPU_FALLBACK_CPU: no GPU adapter active; executed deterministically on parallel CPU rayon backend";

// ============================================================================
// Unified Device / Kernel Dispatch Contract
// ============================================================================

/// Execution device selector for Tier-A cryptographic kernels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum DeviceMode {
    /// Prefer GPU when available (with `gpu-wgpu`), otherwise silently run on CPU.
    #[default]
    Auto,
    /// Strictly execute on the deterministic CPU SIMD / Rayon backend.
    Cpu,
    /// Request GPU execution; emit `W_GPU_FALLBACK_CPU` if no GPU adapter is active.
    Gpu,
}

impl DeviceMode {
    /// Parse a CLI/config device string (`"auto" | "cpu" | "gpu"`).
    pub fn from_str_lossy(device: &str) -> Self {
        match device.trim().to_ascii_lowercase().as_str() {
            "gpu" => Self::Gpu,
            "cpu" => Self::Cpu,
            _ => Self::Auto,
        }
    }

    /// Strictly parse a device selector, rejecting unknown typos instead of
    /// silently falling back to `auto`.
    pub fn parse(device: &str) -> Result<Self, String> {
        match device.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "cpu" | "simd" => Ok(Self::Cpu),
            "gpu" => Ok(Self::Gpu),
            other => Err(format!(
                "invalid device `{other}` (expected auto|cpu|gpu)"
            )),
        }
    }
}

/// Configuration passed to device-aware Tier-A kernels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct KernelConfig {
    pub device: DeviceMode,
}

impl KernelConfig {
    pub const fn auto() -> Self {
        Self {
            device: DeviceMode::Auto,
        }
    }

    pub const fn cpu() -> Self {
        Self {
            device: DeviceMode::Cpu,
        }
    }

    pub const fn gpu() -> Self {
        Self {
            device: DeviceMode::Gpu,
        }
    }

    pub fn from_device_str(device: &str) -> Self {
        Self {
            device: DeviceMode::from_str_lossy(device),
        }
    }
}

/// Actual backend that executed a Tier-A kernel.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecutionBackend {
    /// Safe `pulp` SIMD CPU backend.
    CpuSimd,
    /// Deterministic `rayon` / sequential CPU backend.
    CpuRayon,
    /// Real `wgpu` WebGPU/Vulkan/Metal/DX12 compute shader backend.
    WgpuGpu,
}

/// Structured result returned by device-aware Tier-A kernels.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelOutcome<T> {
    pub value: T,
    pub backend: ExecutionBackend,
    pub warning: Option<String>,
}

/// Whether the optional `gpu-wgpu` compute-shader backend is compiled in.
pub const fn wgpu_feature_enabled() -> bool {
    cfg!(feature = "gpu-wgpu")
}

/// Check `device` hint and return the structured GPU-to-CPU fallback warning if `"gpu"` was requested.
pub fn device_fallback_warning(device: &str) -> Option<String> {
    if device.trim().eq_ignore_ascii_case("gpu") {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    }
}

// ============================================================================
// WGSL Compute Shaders (Real Tier-A GPU Kernels)
// ============================================================================

/// WGSL compute shader for packed `u32` batch XOR (`@compute @workgroup_size(64)`).
pub const BATCH_XOR_WGSL: &str = r#"
@group(0) @binding(0) var<storage, read> lhs: array<u32>;
@group(0) @binding(1) var<storage, read> rhs: array<u32>;
@group(0) @binding(2) var<storage, read_write> out: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    if (idx < arrayLength(&out)) {
        out[idx] = lhs[idx] ^ rhs[idx];
    }
}
"#;

/// WGSL compute shader for branchless batch addition modulo q = 3329 (`@compute @workgroup_size(64)`).
pub const BATCH_ADD_MOD3329_WGSL: &str = r#"
const NTT_Q: u32 = 3329u;

@group(0) @binding(0) var<storage, read> lhs: array<u32>;
@group(0) @binding(1) var<storage, read> rhs: array<u32>;
@group(0) @binding(2) var<storage, read_write> out: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    if (idx < arrayLength(&out)) {
        let a = lhs[idx] % NTT_Q;
        let b = rhs[idx] % NTT_Q;
        let s = a + b;
        out[idx] = select(s, s - NTT_Q, s >= NTT_Q);
    }
}
"#;

/// WGSL compute shader for one iterative Cooley-Tukey DIT NTT butterfly stage modulo q = 3329.
pub const NTT_STAGE_MOD3329_WGSL: &str = r#"
const NTT_Q: u32 = 3329u;

struct NttStageParams {
    n: u32,
    len: u32,
    half_len: u32,
    _pad: u32,
}

@group(0) @binding(0) var<uniform> params: NttStageParams;
@group(0) @binding(1) var<storage, read> twiddles: array<u32>;
@group(0) @binding(2) var<storage, read_write> data: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let butterfly_idx = gid.x;
    let total_butterflies = params.n / 2u;
    if (butterfly_idx >= total_butterflies) {
        return;
    }

    let block = butterfly_idx / params.half_len;
    let j = butterfly_idx % params.half_len;
    let base = block * params.len;
    let i0 = base + j;
    let i1 = i0 + params.half_len;

    let u = data[i0];
    let v = (data[i1] * twiddles[j]) % NTT_Q;

    let sum = u + v;
    data[i0] = select(sum, sum - NTT_Q, sum >= NTT_Q);

    let diff = u + NTT_Q - v;
    data[i1] = select(diff, diff - NTT_Q, diff >= NTT_Q);
}
"#;

/// Alias for `NTT_STAGE_MOD3329_WGSL` (radix-2 Cooley-Tukey NTT butterfly kernel mod 3329).
pub const NTT_BUTTERFLY_MOD3329_WGSL: &str = NTT_STAGE_MOD3329_WGSL;

/// WGSL compute shader for parallel BLAKE3 parent-node compression over pairs of 32-byte hashes.
pub const MERKLE_PAIR_HASH_WGSL: &str = r#"
const IV0: u32 = 0x6A09E667u;
const IV1: u32 = 0xBB67AE85u;
const IV2: u32 = 0x3C6EF372u;
const IV3: u32 = 0xA54FF53Au;
const IV4: u32 = 0x510E527Fu;
const IV5: u32 = 0x9B05688Cu;
const IV6: u32 = 0x1F83D9ABu;
const IV7: u32 = 0x5BE0CD19u;
const FLAG_PARENT: u32 = 4u;

@group(0) @binding(0) var<storage, read> child_pairs: array<u32>;
@group(0) @binding(1) var<storage, read_write> parents: array<u32>;

fn rotr32(x: u32, n: u32) -> u32 {
    return (x >> n) | (x << (32u - n));
}

fn blake3_g(
    s: ptr<function, array<u32, 16>>,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    mx: u32,
    my: u32,
) {
    (*s)[a] = (*s)[a] + (*s)[b] + mx;
    (*s)[d] = rotr32((*s)[d] ^ (*s)[a], 16u);
    (*s)[c] = (*s)[c] + (*s)[d];
    (*s)[b] = rotr32((*s)[b] ^ (*s)[c], 12u);
    (*s)[a] = (*s)[a] + (*s)[b] + my;
    (*s)[d] = rotr32((*s)[d] ^ (*s)[a], 8u);
    (*s)[c] = (*s)[c] + (*s)[d];
    (*s)[b] = rotr32((*s)[b] ^ (*s)[c], 7u);
}

fn blake3_round(s: ptr<function, array<u32, 16>>, m: array<u32, 16>) {
    blake3_g(s, 0u, 4u, 8u, 12u, m[0], m[1]);
    blake3_g(s, 1u, 5u, 9u, 13u, m[2], m[3]);
    blake3_g(s, 2u, 6u, 10u, 14u, m[4], m[5]);
    blake3_g(s, 3u, 7u, 11u, 15u, m[6], m[7]);
    blake3_g(s, 0u, 5u, 10u, 15u, m[8], m[9]);
    blake3_g(s, 1u, 6u, 11u, 12u, m[10], m[11]);
    blake3_g(s, 2u, 7u, 8u, 13u, m[12], m[13]);
    blake3_g(s, 3u, 4u, 9u, 14u, m[14], m[15]);
}

fn blake3_permute(m: array<u32, 16>) -> array<u32, 16> {
    var out: array<u32, 16>;
    out[0] = m[2];
    out[1] = m[6];
    out[2] = m[3];
    out[3] = m[10];
    out[4] = m[7];
    out[5] = m[0];
    out[6] = m[4];
    out[7] = m[13];
    out[8] = m[1];
    out[9] = m[11];
    out[10] = m[12];
    out[11] = m[5];
    out[12] = m[9];
    out[13] = m[14];
    out[14] = m[15];
    out[15] = m[8];
    return out;
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let pair_idx = gid.x;
    let num_pairs = arrayLength(&parents) / 8u;
    if (pair_idx >= num_pairs) {
        return;
    }

    var m: array<u32, 16>;
    let in_base = pair_idx * 16u;
    for (var i: u32 = 0u; i < 16u; i = i + 1u) {
        m[i] = child_pairs[in_base + i];
    }

    var s: array<u32, 16> = array<u32, 16>(
        IV0, IV1, IV2, IV3,
        IV4, IV5, IV6, IV7,
        IV0, IV1, IV2, IV3,
        0u, 0u, 64u, FLAG_PARENT,
    );

    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);

    let out_base = pair_idx * 8u;
    for (var i: u32 = 0u; i < 8u; i = i + 1u) {
        parents[out_base + i] = s[i] ^ s[i + 8u];
    }
}
"#;

/// Tier-B WGSL compute shader for algebraic GF(2^8) NIST FIPS 197 AES S-box sweep
/// across packed 4-byte `u32` words (`@compute @workgroup_size(64)`).
pub const AES_SBOX_SWEEP_WGSL: &str = r#"
@group(0) @binding(0) var<storage, read> packed_in: array<u32>;
@group(0) @binding(1) var<storage, read_write> packed_out: array<u32>;

fn gf256_mul(a_in: u32, b_in: u32) -> u32 {
    var a: u32 = a_in & 0xFFu;
    var b: u32 = b_in & 0xFFu;
    var p: u32 = 0u;
    for (var i: u32 = 0u; i < 8u; i = i + 1u) {
        if ((b & 1u) != 0u) {
            p = p ^ a;
        }
        let hi = a & 0x80u;
        a = (a << 1u) & 0xFFu;
        if (hi != 0u) {
            a = a ^ 0x1Bu;
        }
        b = b >> 1u;
    }
    return p;
}

fn gf256_inv(x: u32) -> u32 {
    let x2 = gf256_mul(x, x);
    let x3 = gf256_mul(x2, x);
    let x6 = gf256_mul(x3, x3);
    let x12 = gf256_mul(x6, x6);
    let x15 = gf256_mul(x12, x3);
    let x30 = gf256_mul(x15, x15);
    let x60 = gf256_mul(x30, x30);
    let x120 = gf256_mul(x60, x60);
    let x126 = gf256_mul(x120, x6);
    let x127 = gf256_mul(x126, x);
    return gf256_mul(x127, x127);
}

fn rotl8(x: u32, n: u32) -> u32 {
    return ((x << n) | (x >> (8u - n))) & 0xFFu;
}

fn aes_sbox_byte(x: u32) -> u32 {
    let inv = gf256_inv(x);
    return (inv ^ rotl8(inv, 1u) ^ rotl8(inv, 2u) ^ rotl8(inv, 3u) ^ rotl8(inv, 4u) ^ 0x63u) & 0xFFu;
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    if (idx >= arrayLength(&packed_out)) {
        return;
    }
    let w = packed_in[idx];
    let b0 = aes_sbox_byte(w & 0xFFu);
    let b1 = aes_sbox_byte((w >> 8u) & 0xFFu);
    let b2 = aes_sbox_byte((w >> 16u) & 0xFFu);
    let b3 = aes_sbox_byte((w >> 24u) & 0xFFu);
    packed_out[idx] = b0 | (b1 << 8u) | (b2 << 16u) | (b3 << 24u);
}
"#;

/// Tier-B WGSL compute shader for parallel ChaCha20 ARX quarter-round sweep
/// across 4-word `[u32; 4]` states (`@compute @workgroup_size(64)`).
pub const ARX_CHACHA_QR_SWEEP_WGSL: &str = r#"
@group(0) @binding(0) var<storage, read> states_in: array<u32>;
@group(0) @binding(1) var<storage, read_write> states_out: array<u32>;

fn rotl32(x: u32, n: u32) -> u32 {
    return (x << n) | (x >> (32u - n));
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    let num_states = arrayLength(&states_out) / 4u;
    if (idx >= num_states) {
        return;
    }
    let base = idx * 4u;
    var a: u32 = states_in[base + 0u];
    var b: u32 = states_in[base + 1u];
    var c: u32 = states_in[base + 2u];
    var d: u32 = states_in[base + 3u];

    a = a + b;
    d = rotl32(d ^ a, 16u);
    c = c + d;
    b = rotl32(b ^ c, 12u);
    a = a + b;
    d = rotl32(d ^ a, 8u);
    c = c + d;
    b = rotl32(b ^ c, 7u);

    states_out[base + 0u] = a;
    states_out[base + 1u] = b;
    states_out[base + 2u] = c;
    states_out[base + 3u] = d;
}
"#;

// ============================================================================
// Safe `pulp` SIMD Kernels (Always Enabled, `#![forbid(unsafe_code)]`)
// ============================================================================

struct ArchNameOp;

impl WithSimd for ArchNameOp {
    type Output = &'static str;

    #[inline(always)]
    fn with_simd<S: Simd>(self, _simd: S) -> &'static str {
        if S::IS_SCALAR {
            return "scalar";
        }
        let name = core::any::type_name::<S>();
        if name.ends_with("::V4") {
            "x86-v4-avx512"
        } else if name.ends_with("::V3") {
            "x86-v3-avx2"
        } else if name.ends_with("::Neon") {
            "aarch64-neon"
        } else if name.ends_with("::RelaxedSimd") {
            "wasm32-relaxed-simd128"
        } else if name.ends_with("::Simd128") {
            "wasm32-simd128"
        } else {
            name
        }
    }
}

/// Report the active `pulp` runtime SIMD dispatch architecture.
pub fn simd_arch_name() -> &'static str {
    Arch::new().dispatch(ArchNameOp)
}

struct SimdXorBytes<'a> {
    a: &'a [u8],
    b: &'a [u8],
    out: &'a mut [u8],
}

impl WithSimd for SimdXorBytes<'_> {
    type Output = ();

    #[inline(always)]
    fn with_simd<S: Simd>(self, simd: S) {
        let (a_head, a_tail) = S::as_simd_u8s(self.a);
        let (b_head, b_tail) = S::as_simd_u8s(self.b);
        let (o_head, o_tail) = S::as_mut_simd_u8s(self.out);

        for ((&va, &vb), vo) in a_head.iter().zip(b_head.iter()).zip(o_head.iter_mut()) {
            *vo = simd.xor_u8s(va, vb);
        }
        for ((&xa, &xb), xo) in a_tail.iter().zip(b_tail.iter()).zip(o_tail.iter_mut()) {
            *xo = xa ^ xb;
        }
    }
}

/// Safe `pulp` SIMD-vectorized bytewise XOR over arbitrary lengths (with tail handling).
pub fn simd_xor_bytes(a: &[u8], b: &[u8]) -> Vec<u8> {
    assert_eq!(
        a.len(),
        b.len(),
        "simd_xor_bytes requires equal-length slices (got {} vs {})",
        a.len(),
        b.len()
    );
    let mut out = vec![0u8; a.len()];
    Arch::new().dispatch(SimdXorBytes {
        a,
        b,
        out: &mut out,
    });
    out
}

/// Constant-time branchless reduction of any `u16` in `0..=65535` into `[0, 3329)` using SIMD.
///
/// For any `x: u16` and `c in 1..=65535`:
/// - If `x >= c`: `x.wrapping_sub(c) = x - c < x`, so `min(x, x.wrapping_sub(c)) = x - c`.
/// - If `x < c`:  `x.wrapping_sub(c) = x + (65536 - c) > x`, so `min(x, x.wrapping_sub(c)) = x`.
/// Applying `c = 16q, 8q, 4q, 2q, q` reduces any `u16` to `x % 3329` with zero branches.
#[inline(always)]
fn reduce_u16_mod3329_simd<S: Simd>(simd: S, mut x: S::u16s) -> S::u16s {
    for mult in [16u16, 8, 4, 2, 1] {
        let c = simd.splat_u16s(mult * NTT_Q_U16);
        x = simd.min_u16s(x, simd.sub_u16s(x, c));
    }
    x
}

#[inline(always)]
fn reduce_u16_mod3329_scalar(mut x: u16) -> u16 {
    for mult in [16u16, 8, 4, 2, 1] {
        let c = mult * NTT_Q_U16;
        x = x.min(x.wrapping_sub(c));
    }
    x
}

struct SimdBatchAddMod3329<'a> {
    a: &'a [u16],
    b: &'a [u16],
    out: &'a mut [u16],
}

impl WithSimd for SimdBatchAddMod3329<'_> {
    type Output = ();

    #[inline(always)]
    fn with_simd<S: Simd>(self, simd: S) {
        let (a_head, a_tail) = S::as_simd_u16s(self.a);
        let (b_head, b_tail) = S::as_simd_u16s(self.b);
        let (o_head, o_tail) = S::as_mut_simd_u16s(self.out);
        let q = simd.splat_u16s(NTT_Q_U16);

        for ((&va, &vb), vo) in a_head.iter().zip(b_head.iter()).zip(o_head.iter_mut()) {
            let ra = reduce_u16_mod3329_simd(simd, va);
            let rb = reduce_u16_mod3329_simd(simd, vb);
            let sum = simd.add_u16s(ra, rb);
            *vo = simd.min_u16s(sum, simd.sub_u16s(sum, q));
        }
        for ((&xa, &xb), xo) in a_tail.iter().zip(b_tail.iter()).zip(o_tail.iter_mut()) {
            let sum = reduce_u16_mod3329_scalar(xa) + reduce_u16_mod3329_scalar(xb);
            *xo = sum.min(sum.wrapping_sub(NTT_Q_U16));
        }
    }
}

/// Branchless, constant-time `pulp` SIMD batch addition modulo 3329.
pub fn simd_batch_add_mod3329(a: &[u16], b: &[u16]) -> Vec<u16> {
    assert_eq!(
        a.len(),
        b.len(),
        "simd_batch_add_mod3329 requires equal-length slices (got {} vs {})",
        a.len(),
        b.len()
    );
    let mut out = vec![0u16; a.len()];
    Arch::new().dispatch(SimdBatchAddMod3329 {
        a,
        b,
        out: &mut out,
    });
    out
}

struct SimdBatchSubMod3329<'a> {
    a: &'a [u16],
    b: &'a [u16],
    out: &'a mut [u16],
}

impl WithSimd for SimdBatchSubMod3329<'_> {
    type Output = ();

    #[inline(always)]
    fn with_simd<S: Simd>(self, simd: S) {
        let (a_head, a_tail) = S::as_simd_u16s(self.a);
        let (b_head, b_tail) = S::as_simd_u16s(self.b);
        let (o_head, o_tail) = S::as_mut_simd_u16s(self.out);
        let q = simd.splat_u16s(NTT_Q_U16);

        for ((&va, &vb), vo) in a_head.iter().zip(b_head.iter()).zip(o_head.iter_mut()) {
            let ra = reduce_u16_mod3329_simd(simd, va);
            let rb = reduce_u16_mod3329_simd(simd, vb);
            let diff = simd.sub_u16s(ra, rb);
            *vo = simd.min_u16s(diff, simd.add_u16s(diff, q));
        }
        for ((&xa, &xb), xo) in a_tail.iter().zip(b_tail.iter()).zip(o_tail.iter_mut()) {
            let diff = reduce_u16_mod3329_scalar(xa).wrapping_sub(reduce_u16_mod3329_scalar(xb));
            *xo = diff.min(diff.wrapping_add(NTT_Q_U16));
        }
    }
}

/// Branchless, constant-time `pulp` SIMD batch subtraction modulo 3329.
pub fn simd_batch_sub_mod3329(a: &[u16], b: &[u16]) -> Vec<u16> {
    assert_eq!(
        a.len(),
        b.len(),
        "simd_batch_sub_mod3329 requires equal-length slices (got {} vs {})",
        a.len(),
        b.len()
    );
    let mut out = vec![0u16; a.len()];
    Arch::new().dispatch(SimdBatchSubMod3329 {
        a,
        b,
        out: &mut out,
    });
    out
}

/// Constant-time Boyar-Peralta (2010) 115-gate combinational AES S-box over SIMD `u64s`.
///
/// Bit ordering: `u[0]` = MSB (bit 7), `u[7]` = LSB (bit 0).
/// Evaluates `64 * S::U64_LANES` independent S-box lookups in parallel with ZERO table lookups
/// (256 bytes/step on AVX2, 512 bytes/step on AVX-512, 128 bytes/step on NEON/WASM128, 64 on Scalar).
#[inline(always)]
fn boyar_peralta_aes_sbox_simd<S: Simd>(simd: S, u: [S::u64s; 8]) -> [S::u64s; 8] {
    let [u0, u1, u2, u3, u4, u5, u6, u7] = u;

    // Top linear transformation (23 XOR gates)
    let y14 = simd.xor_u64s(u3, u5);
    let y13 = simd.xor_u64s(u0, u6);
    let y9 = simd.xor_u64s(u0, u3);
    let y8 = simd.xor_u64s(u0, u5);
    let t0 = simd.xor_u64s(u1, u2);
    let y1 = simd.xor_u64s(t0, u7);
    let y4 = simd.xor_u64s(y1, u3);
    let y12 = simd.xor_u64s(y13, y14);
    let y2 = simd.xor_u64s(y1, u0);
    let y5 = simd.xor_u64s(y1, u6);
    let y3 = simd.xor_u64s(y5, y8);
    let t1 = simd.xor_u64s(u4, y12);
    let y15 = simd.xor_u64s(t1, u5);
    let y20 = simd.xor_u64s(t1, u1);
    let y6 = simd.xor_u64s(y15, u7);
    let y10 = simd.xor_u64s(y15, t0);
    let y11 = simd.xor_u64s(y20, y9);
    let y7 = simd.xor_u64s(u7, y11);
    let y17 = simd.xor_u64s(y10, y11);
    let y19 = simd.xor_u64s(y10, y8);
    let y16 = simd.xor_u64s(t0, y11);
    let y21 = simd.xor_u64s(y13, y16);
    let y18 = simd.xor_u64s(u0, y16);

    // Middle non-linear transformation (GF(2^8) inversion in tower field: 32 AND + 30 XOR gates)
    let t2 = simd.and_u64s(y12, y15);
    let t3 = simd.and_u64s(y3, y6);
    let t4 = simd.xor_u64s(t3, t2);
    let t5 = simd.and_u64s(y4, u7);
    let t6 = simd.xor_u64s(t5, t2);
    let t7 = simd.and_u64s(y13, y16);
    let t8 = simd.and_u64s(y5, y1);
    let t9 = simd.xor_u64s(t8, t7);
    let t10 = simd.and_u64s(y2, y7);
    let t11 = simd.xor_u64s(t10, t7);
    let t12 = simd.and_u64s(y9, y11);
    let t13 = simd.and_u64s(y14, y17);
    let t14 = simd.xor_u64s(t13, t12);
    let t15 = simd.and_u64s(y8, y10);
    let t16 = simd.xor_u64s(t15, t12);
    let t17 = simd.xor_u64s(t4, t14);
    let t18 = simd.xor_u64s(t6, t16);
    let t19 = simd.xor_u64s(t9, t14);
    let t20 = simd.xor_u64s(t11, t16);
    let t21 = simd.xor_u64s(t17, y20);
    let t22 = simd.xor_u64s(t18, y19);
    let t23 = simd.xor_u64s(t19, y21);
    let t24 = simd.xor_u64s(t20, y18);
    let t25 = simd.xor_u64s(t21, t22);
    let t26 = simd.and_u64s(t21, t23);
    let t27 = simd.xor_u64s(t24, t26);
    let t28 = simd.and_u64s(t25, t27);
    let t29 = simd.xor_u64s(t28, t22);
    let t30 = simd.xor_u64s(t23, t24);
    let t31 = simd.xor_u64s(t22, t26);
    let t32 = simd.and_u64s(t31, t30);
    let t33 = simd.xor_u64s(t32, t24);
    let t34 = simd.xor_u64s(t23, t33);
    let t35 = simd.xor_u64s(t27, t33);
    let t36 = simd.and_u64s(t24, t35);
    let t37 = simd.xor_u64s(t36, t34);
    let t38 = simd.xor_u64s(t27, t36);
    let t39 = simd.and_u64s(t29, t38);
    let t40 = simd.xor_u64s(t25, t39);
    let t41 = simd.xor_u64s(t40, t37);
    let t42 = simd.xor_u64s(t29, t33);
    let t43 = simd.xor_u64s(t29, t40);
    let t44 = simd.xor_u64s(t33, t37);
    let t45 = simd.xor_u64s(t42, t41);

    let z0 = simd.and_u64s(t44, y15);
    let z1 = simd.and_u64s(t37, y6);
    let z2 = simd.and_u64s(t33, u7);
    let z3 = simd.and_u64s(t43, y16);
    let z4 = simd.and_u64s(t40, y1);
    let z5 = simd.and_u64s(t29, y7);
    let z6 = simd.and_u64s(t42, y11);
    let z7 = simd.and_u64s(t45, y17);
    let z8 = simd.and_u64s(t41, y10);
    let z9 = simd.and_u64s(t44, y12);
    let z10 = simd.and_u64s(t37, y3);
    let z11 = simd.and_u64s(t33, y4);
    let z12 = simd.and_u64s(t43, y13);
    let z13 = simd.and_u64s(t40, y5);
    let z14 = simd.and_u64s(t29, y2);
    let z15 = simd.and_u64s(t42, y9);
    let z16 = simd.and_u64s(t45, y14);
    let z17 = simd.and_u64s(t41, y8);

    // Bottom linear transformation + 0x63 affine constant (via XNOR on s1, s2, s6, s7)
    let t46 = simd.xor_u64s(z15, z16);
    let t47 = simd.xor_u64s(z10, z11);
    let t48 = simd.xor_u64s(z5, z13);
    let t49 = simd.xor_u64s(z9, z10);
    let t50 = simd.xor_u64s(z2, z12);
    let t51 = simd.xor_u64s(z2, z5);
    let t52 = simd.xor_u64s(z7, z8);
    let t53 = simd.xor_u64s(z0, z3);
    let t54 = simd.xor_u64s(z6, z7);
    let t55 = simd.xor_u64s(z16, z17);
    let t56 = simd.xor_u64s(z12, t48);
    let t57 = simd.xor_u64s(t50, t53);
    let t58 = simd.xor_u64s(z4, t46);
    let t59 = simd.xor_u64s(z3, t54);
    let t60 = simd.xor_u64s(t46, t57);
    let t61 = simd.xor_u64s(z14, t57);
    let t62 = simd.xor_u64s(t52, t58);
    let t63 = simd.xor_u64s(t49, t58);
    let t64 = simd.xor_u64s(z4, t59);
    let t65 = simd.xor_u64s(t61, t62);
    let t66 = simd.xor_u64s(z1, t63);

    let s0 = simd.xor_u64s(t59, t63);
    let s6 = simd.not_u64s(simd.xor_u64s(t56, t62));
    let s7 = simd.not_u64s(simd.xor_u64s(t48, t60));
    let t67 = simd.xor_u64s(t64, t65);
    let s3 = simd.xor_u64s(t53, t66);
    let s4 = simd.xor_u64s(t51, t66);
    let s5 = simd.xor_u64s(t47, t65);
    let s1 = simd.not_u64s(simd.xor_u64s(t64, s3));
    let s2 = simd.not_u64s(simd.xor_u64s(t55, t67));

    [s0, s1, s2, s3, s4, s5, s6, s7]
}

struct SimdBitsliceAesSbox<'a> {
    planes: &'a mut [Vec<u64>; 8],
}

impl WithSimd for SimdBitsliceAesSbox<'_> {
    type Output = ();

    #[inline(always)]
    fn with_simd<S: Simd>(self, simd: S) {
        let [p0, p1, p2, p3, p4, p5, p6, p7] = self.planes;
        let (h0, t0) = S::as_mut_simd_u64s(p0);
        let (h1, t1) = S::as_mut_simd_u64s(p1);
        let (h2, t2) = S::as_mut_simd_u64s(p2);
        let (h3, t3) = S::as_mut_simd_u64s(p3);
        let (h4, t4) = S::as_mut_simd_u64s(p4);
        let (h5, t5) = S::as_mut_simd_u64s(p5);
        let (h6, t6) = S::as_mut_simd_u64s(p6);
        let (h7, t7) = S::as_mut_simd_u64s(p7);

        for i in 0..h0.len() {
            let out = boyar_peralta_aes_sbox_simd(
                simd,
                [h0[i], h1[i], h2[i], h3[i], h4[i], h5[i], h6[i], h7[i]],
            );
            h0[i] = out[0];
            h1[i] = out[1];
            h2[i] = out[2];
            h3[i] = out[3];
            h4[i] = out[4];
            h5[i] = out[5];
            h6[i] = out[6];
            h7[i] = out[7];
        }

        let scalar = Scalar::new();
        for i in 0..t0.len() {
            let out = boyar_peralta_aes_sbox_simd(
                scalar,
                [t0[i], t1[i], t2[i], t3[i], t4[i], t5[i], t6[i], t7[i]],
            );
            t0[i] = out[0];
            t1[i] = out[1];
            t2[i] = out[2];
            t3[i] = out[3];
            t4[i] = out[4];
            t5[i] = out[5];
            t6[i] = out[6];
            t7[i] = out[7];
        }
    }
}

/// Constant-time Boyar-Peralta bitsliced NIST FIPS 197 AES S-box batch evaluation.
///
/// Packs `inputs` into 8 bit-planes of `u64` words (64 bytes per word), evaluates the
/// table-free Boyar-Peralta circuit across SIMD `u64s` vectors via `pulp::Arch::new()`,
/// and unpacks the exact `inputs.len()` output bytes.
pub fn simd_bitslice_aes_sbox_batch(inputs: &[u8]) -> Vec<u8> {
    if inputs.is_empty() {
        return Vec::new();
    }

    let n_words = inputs.len().div_ceil(64);
    let mut planes: [Vec<u64>; 8] = core::array::from_fn(|_| vec![0u64; n_words]);

    // Transpose bytes into 8 bit-planes (planes[0] = MSB bit 7, planes[7] = LSB bit 0).
    for (word_idx, chunk) in inputs.chunks(64).enumerate() {
        let mut p = [0u64; 8];
        for (bit_pos, &byte) in chunk.iter().enumerate() {
            let b = byte as u64;
            p[0] |= ((b >> 7) & 1) << bit_pos;
            p[1] |= ((b >> 6) & 1) << bit_pos;
            p[2] |= ((b >> 5) & 1) << bit_pos;
            p[3] |= ((b >> 4) & 1) << bit_pos;
            p[4] |= ((b >> 3) & 1) << bit_pos;
            p[5] |= ((b >> 2) & 1) << bit_pos;
            p[6] |= ((b >> 1) & 1) << bit_pos;
            p[7] |= (b & 1) << bit_pos;
        }
        for k in 0..8 {
            planes[k][word_idx] = p[k];
        }
    }

    Arch::new().dispatch(SimdBitsliceAesSbox {
        planes: &mut planes,
    });

    // Untranspose the 8 output bit-planes back into bytes.
    let mut out = vec![0u8; inputs.len()];
    for (word_idx, out_chunk) in out.chunks_mut(64).enumerate() {
        let p = [
            planes[0][word_idx],
            planes[1][word_idx],
            planes[2][word_idx],
            planes[3][word_idx],
            planes[4][word_idx],
            planes[5][word_idx],
            planes[6][word_idx],
            planes[7][word_idx],
        ];
        for (bit_pos, dst) in out_chunk.iter_mut().enumerate() {
            let byte = (((p[0] >> bit_pos) & 1) << 7)
                | (((p[1] >> bit_pos) & 1) << 6)
                | (((p[2] >> bit_pos) & 1) << 5)
                | (((p[3] >> bit_pos) & 1) << 4)
                | (((p[4] >> bit_pos) & 1) << 3)
                | (((p[5] >> bit_pos) & 1) << 2)
                | (((p[6] >> bit_pos) & 1) << 1)
                | ((p[7] >> bit_pos) & 1);
            *dst = byte as u8;
        }
    }
    out
}

struct SimdWalshHadamard<'a> {
    data: &'a mut [i64],
}

impl WithSimd for SimdWalshHadamard<'_> {
    type Output = ();

    #[inline(always)]
    fn with_simd<S: Simd>(self, simd: S) {
        let n = self.data.len();
        let mut half = 1usize;
        while half < n {
            let step = half << 1;
            if half >= S::I64_LANES {
                for block in self.data.chunks_exact_mut(step) {
                    let (lo, hi) = block.split_at_mut(half);
                    let (lo_head, lo_tail) = S::as_mut_simd_i64s(lo);
                    let (hi_head, hi_tail) = S::as_mut_simd_i64s(hi);
                    for (vlo, vhi) in lo_head.iter_mut().zip(hi_head.iter_mut()) {
                        let a = *vlo;
                        let b = *vhi;
                        *vlo = simd.add_i64s(a, b);
                        *vhi = simd.sub_i64s(a, b);
                    }
                    for (x, y) in lo_tail.iter_mut().zip(hi_tail.iter_mut()) {
                        let a = *x;
                        let b = *y;
                        *x = a + b;
                        *y = a - b;
                    }
                }
            } else {
                for block in self.data.chunks_exact_mut(step) {
                    let (lo, hi) = block.split_at_mut(half);
                    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
                        let a = *x;
                        let b = *y;
                        *x = a + b;
                        *y = a - b;
                    }
                }
            }
            half = step;
        }
    }
}

/// Safe `pulp` SIMD-accelerated in-place Fast Walsh-Hadamard Transform (FWHT) for LAT/DDT sweeps.
///
/// Requires `data.len()` to be a power of two (empty or length-1 slices are a no-op).
pub fn simd_walsh_hadamard_u32(data: &mut [i64]) {
    if data.len() <= 1 {
        return;
    }
    assert!(
        data.len().is_power_of_two(),
        "simd_walsh_hadamard_u32 requires power-of-two length, got {}",
        data.len()
    );
    Arch::new().dispatch(SimdWalshHadamard { data });
}

struct SimdArxChachaQr<'a> {
    a: &'a mut [u32],
    b: &'a mut [u32],
    c: &'a mut [u32],
    d: &'a mut [u32],
}

impl WithSimd for SimdArxChachaQr<'_> {
    type Output = ();

    #[inline(always)]
    fn with_simd<S: Simd>(self, simd: S) {
        let (a_h, a_t) = S::as_mut_simd_u32s(self.a);
        let (b_h, b_t) = S::as_mut_simd_u32s(self.b);
        let (c_h, c_t) = S::as_mut_simd_u32s(self.c);
        let (d_h, d_t) = S::as_mut_simd_u32s(self.d);

        let sh16 = simd.splat_u32s(16);
        let sh12 = simd.splat_u32s(12);
        let sh20 = simd.splat_u32s(20);
        let sh8 = simd.splat_u32s(8);
        let sh24 = simd.splat_u32s(24);
        let sh7 = simd.splat_u32s(7);
        let sh25 = simd.splat_u32s(25);

        for i in 0..a_h.len() {
            let mut a = a_h[i];
            let mut b = b_h[i];
            let mut c = c_h[i];
            let mut d = d_h[i];

            a = simd.add_u32s(a, b);
            let t = simd.xor_u32s(d, a);
            d = simd.or_u32s(
                simd.wrapping_dyn_shl_u32s(t, sh16),
                simd.wrapping_dyn_shr_u32s(t, sh16),
            );
            c = simd.add_u32s(c, d);
            let t = simd.xor_u32s(b, c);
            b = simd.or_u32s(
                simd.wrapping_dyn_shl_u32s(t, sh12),
                simd.wrapping_dyn_shr_u32s(t, sh20),
            );
            a = simd.add_u32s(a, b);
            let t = simd.xor_u32s(d, a);
            d = simd.or_u32s(
                simd.wrapping_dyn_shl_u32s(t, sh8),
                simd.wrapping_dyn_shr_u32s(t, sh24),
            );
            c = simd.add_u32s(c, d);
            let t = simd.xor_u32s(b, c);
            b = simd.or_u32s(
                simd.wrapping_dyn_shl_u32s(t, sh7),
                simd.wrapping_dyn_shr_u32s(t, sh25),
            );

            a_h[i] = a;
            b_h[i] = b;
            c_h[i] = c;
            d_h[i] = d;
        }

        for i in 0..a_t.len() {
            let mut a = a_t[i];
            let mut b = b_t[i];
            let mut c = c_t[i];
            let mut d = d_t[i];

            a = a.wrapping_add(b);
            d = (d ^ a).rotate_left(16);
            c = c.wrapping_add(d);
            b = (b ^ c).rotate_left(12);
            a = a.wrapping_add(b);
            d = (d ^ a).rotate_left(8);
            c = c.wrapping_add(d);
            b = (b ^ c).rotate_left(7);

            a_t[i] = a;
            b_t[i] = b;
            c_t[i] = c;
            d_t[i] = d;
        }
    }
}

/// Safe `pulp` SIMD-accelerated parallel ChaCha20 ARX quarter-round sweep across 4-word states.
pub fn simd_arx_chacha_qr_sweep(states: &[[u32; 4]]) -> Vec<[u32; 4]> {
    if states.is_empty() {
        return Vec::new();
    }
    let n = states.len();
    let mut a = Vec::with_capacity(n);
    let mut b = Vec::with_capacity(n);
    let mut c = Vec::with_capacity(n);
    let mut d = Vec::with_capacity(n);
    for s in states {
        a.push(s[0]);
        b.push(s[1]);
        c.push(s[2]);
        d.push(s[3]);
    }
    Arch::new().dispatch(SimdArxChachaQr {
        a: &mut a,
        b: &mut b,
        c: &mut c,
        d: &mut d,
    });
    (0..n).map(|i| [a[i], b[i], c[i], d[i]]).collect()
}

// ============================================================================
// Real `wgpu` Tier-A GPU Compute Backend (`#[cfg(feature = "gpu-wgpu")]`)
// ============================================================================

#[cfg(feature = "gpu-wgpu")]
mod wgpu_backend {
    use super::*;
    use std::sync::OnceLock;
    use wgpu::util::DeviceExt;

    /// Errors returned when probing or dispatching on the `wgpu` GPU backend.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum WgpuError {
        /// No compatible hardware or software `wgpu` adapter is available on this host.
        WgpuUnavailable(String),
        /// A compute pipeline dispatch or buffer map operation failed.
        DispatchFailed(String),
    }

    impl core::fmt::Display for WgpuError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::WgpuUnavailable(msg) => write!(f, "WgpuUnavailable: {msg}"),
                Self::DispatchFailed(msg) => write!(f, "DispatchFailed: {msg}"),
            }
        }
    }

    impl std::error::Error for WgpuError {}

    /// Parse, validate, and lower a WGSL compute shader to SPIR-V words via `naga`.
    ///
    /// Guarantees syntax checking, type checking, binding validation, and SPIR-V codegen
    /// even on headless hosts with no physical GPU attached.
    pub fn validate_wgsl_shader(source: &str) -> Result<Vec<u32>, String> {
        let module = naga::front::wgsl::parse_str(source)
            .map_err(|err| format!("WGSL parse error: {}", err.emit_to_string(source)))?;
        let mut validator = naga::valid::Validator::new(
            naga::valid::ValidationFlags::all(),
            naga::valid::Capabilities::all(),
        );
        let info = validator
            .validate(&module)
            .map_err(|err| format!("WGSL validation error: {err}"))?;
        let spv_words =
            naga::back::spv::write_vec(&module, &info, &naga::back::spv::Options::default(), None)
                .map_err(|err| format!("SPIR-V lowering error: {err}"))?;
        if spv_words.is_empty() {
            return Err("SPIR-V lowering produced empty module".to_string());
        }
        Ok(spv_words)
    }

    /// Active `wgpu` GPU compute device context with compiled compute pipelines.
    pub struct WgpuDeviceContext {
        device: wgpu::Device,
        queue: wgpu::Queue,
        adapter_info: wgpu::AdapterInfo,
        is_fallback: bool,
        batch_xor_pipeline: wgpu::ComputePipeline,
        batch_add_mod3329_pipeline: wgpu::ComputePipeline,
        ntt_stage_pipeline: wgpu::ComputePipeline,
        aes_sbox_sweep_pipeline: wgpu::ComputePipeline,
        arx_qr_sweep_pipeline: wgpu::ComputePipeline,
    }

    /// Type alias for `WgpuDeviceContext`.
    pub type WgpuBackend = WgpuDeviceContext;

    impl core::fmt::Debug for WgpuDeviceContext {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("WgpuDeviceContext")
                .field("adapter", &self.adapter_info.name)
                .field("backend", &self.adapter_info.backend)
                .field("device_type", &self.adapter_info.device_type)
                .field("is_fallback", &self.is_fallback)
                .finish()
        }
    }

    impl WgpuDeviceContext {
        /// Probe `wgpu::Instance::default()` for a hardware adapter first, then fall back to
        /// `force_fallback_adapter: true` (e.g., Mesa Lavapipe / llvmpipe). Never panics.
        pub fn try_init() -> Result<Self, WgpuError> {
            std::panic::catch_unwind(Self::try_init_inner).unwrap_or_else(|_| {
                Err(WgpuError::WgpuUnavailable(
                    "wgpu adapter probe panicked in host driver".to_string(),
                ))
            })
        }

        fn try_init_inner() -> Result<Self, WgpuError> {
            let instance = wgpu::Instance::default();

            let (adapter, is_fallback) = if let Some(hw) = pollster::block_on(
                instance.request_adapter(&wgpu::RequestAdapterOptions {
                    power_preference: wgpu::PowerPreference::HighPerformance,
                    compatible_surface: None,
                    force_fallback_adapter: false,
                }),
            ) {
                let info = hw.get_info();
                let software = matches!(info.device_type, wgpu::DeviceType::Cpu);
                (hw, software)
            } else if let Some(sw) = pollster::block_on(instance.request_adapter(
                &wgpu::RequestAdapterOptions {
                    power_preference: wgpu::PowerPreference::LowPower,
                    compatible_surface: None,
                    force_fallback_adapter: true,
                },
            )) {
                (sw, true)
            } else {
                return Err(WgpuError::WgpuUnavailable(
                    "no hardware or software wgpu adapter found".to_string(),
                ));
            };

            let adapter_info = adapter.get_info();
            let (device, queue) = pollster::block_on(adapter.request_device(
                &wgpu::DeviceDescriptor {
                    label: Some("proofoven-tier-a-compute"),
                    required_features: wgpu::Features::empty(),
                    required_limits: wgpu::Limits::downlevel_defaults()
                        .using_resolution(adapter.limits()),
                    memory_hints: wgpu::MemoryHints::Performance,
                },
                None,
            ))
            .map_err(|e| WgpuError::WgpuUnavailable(format!("request_device failed: {e}")))?;

            let xor_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some("proofoven_batch_xor"),
                source: wgpu::ShaderSource::Wgsl(BATCH_XOR_WGSL.into()),
            });
            let batch_xor_pipeline =
                device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some("proofoven_batch_xor_pipeline"),
                    layout: None,
                    module: &xor_shader,
                    entry_point: Some("main"),
                    compilation_options: wgpu::PipelineCompilationOptions::default(),
                    cache: None,
                });

            let add_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some("proofoven_batch_add_mod3329"),
                source: wgpu::ShaderSource::Wgsl(BATCH_ADD_MOD3329_WGSL.into()),
            });
            let batch_add_mod3329_pipeline =
                device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some("proofoven_batch_add_mod3329_pipeline"),
                    layout: None,
                    module: &add_shader,
                    entry_point: Some("main"),
                    compilation_options: wgpu::PipelineCompilationOptions::default(),
                    cache: None,
                });

            let ntt_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some("proofoven_ntt_stage_mod3329"),
                source: wgpu::ShaderSource::Wgsl(NTT_STAGE_MOD3329_WGSL.into()),
            });
            let ntt_stage_pipeline =
                device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some("proofoven_ntt_stage_mod3329_pipeline"),
                    layout: None,
                    module: &ntt_shader,
                    entry_point: Some("main"),
                    compilation_options: wgpu::PipelineCompilationOptions::default(),
                    cache: None,
                });

            let aes_sbox_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some("proofoven_aes_sbox_sweep"),
                source: wgpu::ShaderSource::Wgsl(AES_SBOX_SWEEP_WGSL.into()),
            });
            let aes_sbox_sweep_pipeline =
                device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some("proofoven_aes_sbox_sweep_pipeline"),
                    layout: None,
                    module: &aes_sbox_shader,
                    entry_point: Some("main"),
                    compilation_options: wgpu::PipelineCompilationOptions::default(),
                    cache: None,
                });

            let arx_qr_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some("proofoven_arx_chacha_qr_sweep"),
                source: wgpu::ShaderSource::Wgsl(ARX_CHACHA_QR_SWEEP_WGSL.into()),
            });
            let arx_qr_sweep_pipeline =
                device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some("proofoven_arx_chacha_qr_sweep_pipeline"),
                    layout: None,
                    module: &arx_qr_shader,
                    entry_point: Some("main"),
                    compilation_options: wgpu::PipelineCompilationOptions::default(),
                    cache: None,
                });

            Ok(Self {
                device,
                queue,
                adapter_info,
                is_fallback,
                batch_xor_pipeline,
                batch_add_mod3329_pipeline,
                ntt_stage_pipeline,
                aes_sbox_sweep_pipeline,
                arx_qr_sweep_pipeline,
            })
        }

        /// Adapter metadata reported by `wgpu`.
        pub fn adapter_info(&self) -> &wgpu::AdapterInfo {
            &self.adapter_info
        }

        /// True if the active adapter is a CPU/software fallback adapter (e.g. Lavapipe).
        pub fn is_fallback_adapter(&self) -> bool {
            self.is_fallback
        }

        fn readback_u32_buffer(
            &self,
            src: &wgpu::Buffer,
            byte_len: u64,
            encoder: &mut wgpu::CommandEncoder,
        ) -> wgpu::Buffer {
            let staging = self.device.create_buffer(&wgpu::BufferDescriptor {
                label: Some("proofoven_readback_staging"),
                size: byte_len,
                usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
                mapped_at_creation: false,
            });
            encoder.copy_buffer_to_buffer(src, 0, &staging, 0, byte_len);
            staging
        }

        fn finish_and_read_u32s(
            &self,
            encoder: wgpu::CommandEncoder,
            staging: &wgpu::Buffer,
        ) -> Result<Vec<u32>, WgpuError> {
            self.queue.submit(Some(encoder.finish()));

            let slice = staging.slice(..);
            let (tx, rx) = std::sync::mpsc::channel();
            slice.map_async(wgpu::MapMode::Read, move |res| {
                let _ = tx.send(res);
            });
            self.device.poll(wgpu::Maintain::Wait);
            rx.recv()
                .map_err(|e| WgpuError::DispatchFailed(format!("map channel closed: {e}")))?
                .map_err(|e| WgpuError::DispatchFailed(format!("buffer map failed: {e}")))?;

            let mapped = slice.get_mapped_range();
            let words: Vec<u32> = bytemuck::cast_slice(&mapped).to_vec();
            drop(mapped);
            staging.unmap();
            Ok(words)
        }

        /// Dispatch `BATCH_XOR_WGSL` on GPU storage buffers and read back exact XOR bytes.
        pub fn dispatch_batch_xor(&self, a: &[u8], b: &[u8]) -> Result<Vec<u8>, WgpuError> {
            if a.len() != b.len() {
                return Err(WgpuError::DispatchFailed(format!(
                    "dispatch_batch_xor length mismatch ({} vs {})",
                    a.len(),
                    b.len()
                )));
            }
            if a.is_empty() {
                return Ok(Vec::new());
            }

            let word_len = a.len().div_ceil(4);
            let mut a_words = vec![0u32; word_len];
            let mut b_words = vec![0u32; word_len];
            for (dst, chunk) in a_words.iter_mut().zip(a.chunks(4)) {
                let mut buf = [0u8; 4];
                buf[..chunk.len()].copy_from_slice(chunk);
                *dst = u32::from_le_bytes(buf);
            }
            for (dst, chunk) in b_words.iter_mut().zip(b.chunks(4)) {
                let mut buf = [0u8; 4];
                buf[..chunk.len()].copy_from_slice(chunk);
                *dst = u32::from_le_bytes(buf);
            }

            let byte_len = (word_len * core::mem::size_of::<u32>()) as u64;
            let lhs_buf = self
                .device
                .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                    label: Some("xor_lhs"),
                    contents: bytemuck::cast_slice(&a_words),
                    usage: wgpu::BufferUsages::STORAGE,
                });
            let rhs_buf = self
                .device
                .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                    label: Some("xor_rhs"),
                    contents: bytemuck::cast_slice(&b_words),
                    usage: wgpu::BufferUsages::STORAGE,
                });
            let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
                label: Some("xor_out"),
                size: byte_len,
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
                mapped_at_creation: false,
            });

            let bgl = self.batch_xor_pipeline.get_bind_group_layout(0);
            let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some("xor_bg"),
                layout: &bgl,
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: 0,
                        resource: lhs_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 1,
                        resource: rhs_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 2,
                        resource: out_buf.as_entire_binding(),
                    },
                ],
            });

            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("xor_encoder"),
                });
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("xor_pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&self.batch_xor_pipeline);
                pass.set_bind_group(0, &bind_group, &[]);
                pass.dispatch_workgroups((word_len as u32).div_ceil(64), 1, 1);
            }

            let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
            let words = self.finish_and_read_u32s(encoder, &staging)?;

            let mut out = Vec::with_capacity(a.len());
            for &w in &words {
                out.extend_from_slice(&w.to_le_bytes());
            }
            out.truncate(a.len());
            Ok(out)
        }

        /// Dispatch `BATCH_ADD_MOD3329_WGSL` on GPU storage buffers.
        pub fn dispatch_batch_add_mod3329(
            &self,
            a: &[u16],
            b: &[u16],
        ) -> Result<Vec<u16>, WgpuError> {
            if a.len() != b.len() {
                return Err(WgpuError::DispatchFailed(format!(
                    "dispatch_batch_add_mod3329 length mismatch ({} vs {})",
                    a.len(),
                    b.len()
                )));
            }
            if a.is_empty() {
                return Ok(Vec::new());
            }

            let a_u32: Vec<u32> = a.iter().map(|&x| x as u32).collect();
            let b_u32: Vec<u32> = b.iter().map(|&x| x as u32).collect();
            let byte_len = (a.len() * core::mem::size_of::<u32>()) as u64;

            let lhs_buf = self
                .device
                .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                    label: Some("add3329_lhs"),
                    contents: bytemuck::cast_slice(&a_u32),
                    usage: wgpu::BufferUsages::STORAGE,
                });
            let rhs_buf = self
                .device
                .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                    label: Some("add3329_rhs"),
                    contents: bytemuck::cast_slice(&b_u32),
                    usage: wgpu::BufferUsages::STORAGE,
                });
            let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
                label: Some("add3329_out"),
                size: byte_len,
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
                mapped_at_creation: false,
            });

            let bgl = self.batch_add_mod3329_pipeline.get_bind_group_layout(0);
            let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some("add3329_bg"),
                layout: &bgl,
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: 0,
                        resource: lhs_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 1,
                        resource: rhs_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 2,
                        resource: out_buf.as_entire_binding(),
                    },
                ],
            });

            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("add3329_encoder"),
                });
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("add3329_pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&self.batch_add_mod3329_pipeline);
                pass.set_bind_group(0, &bind_group, &[]);
                pass.dispatch_workgroups((a.len() as u32).div_ceil(64), 1, 1);
            }

            let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
            let words = self.finish_and_read_u32s(encoder, &staging)?;
            Ok(words.into_iter().map(|w| w as u16).collect())
        }

        fn dispatch_ntt_core(&self, input: &[i64], root: i64) -> Result<Vec<i64>, WgpuError> {
            let n = input.len();
            let log_n = n.trailing_zeros();

            // Bit-reversal permutation and reduction into [0, 3329).
            let mut bitrev = vec![0u32; n];
            for (i, &val) in input.iter().enumerate() {
                let rev = i.reverse_bits() >> (usize::BITS - log_n);
                bitrev[rev] = norm_q(val) as u32;
            }

            let byte_len = (n * core::mem::size_of::<u32>()) as u64;
            let data_buf = self
                .device
                .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                    label: Some("ntt_data"),
                    contents: bytemuck::cast_slice(&bitrev),
                    usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
                });

            let bgl = self.ntt_stage_pipeline.get_bind_group_layout(0);
            let mut stage_bind_groups = Vec::with_capacity(log_n as usize);

            let mut len = 2usize;
            while len <= n {
                let half = len / 2;
                let wlen = mod_pow_3329(root, (n / len) as u64);
                let mut twiddles = Vec::with_capacity(half);
                let mut w = 1i64;
                for _ in 0..half {
                    twiddles.push(w as u32);
                    w = (w * wlen) % NTT_Q;
                }

                let params_words: [u32; 4] = [n as u32, len as u32, half as u32, 0u32];
                let params_buf =
                    self.device
                        .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                            label: Some("ntt_stage_params"),
                            contents: bytemuck::cast_slice(&params_words),
                            usage: wgpu::BufferUsages::UNIFORM,
                        });
                let twiddle_buf =
                    self.device
                        .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                            label: Some("ntt_stage_twiddles"),
                            contents: bytemuck::cast_slice(&twiddles),
                            usage: wgpu::BufferUsages::STORAGE,
                        });
                let bg = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                    label: Some("ntt_stage_bg"),
                    layout: &bgl,
                    entries: &[
                        wgpu::BindGroupEntry {
                            binding: 0,
                            resource: params_buf.as_entire_binding(),
                        },
                        wgpu::BindGroupEntry {
                            binding: 1,
                            resource: twiddle_buf.as_entire_binding(),
                        },
                        wgpu::BindGroupEntry {
                            binding: 2,
                            resource: data_buf.as_entire_binding(),
                        },
                    ],
                });
                stage_bind_groups.push(bg);
                len <<= 1;
            }

            let workgroups = ((n / 2) as u32).div_ceil(64);
            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("ntt_encoder"),
                });
            for bg in &stage_bind_groups {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("ntt_stage_pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&self.ntt_stage_pipeline);
                pass.set_bind_group(0, bg, &[]);
                pass.dispatch_workgroups(workgroups, 1, 1);
            }

            let staging = self.readback_u32_buffer(&data_buf, byte_len, &mut encoder);
            let words = self.finish_and_read_u32s(encoder, &staging)?;
            Ok(words.into_iter().map(|w| w as i64).collect())
        }

        /// Dispatch multi-stage forward NTT modulo 3329 on GPU (`NTT_STAGE_MOD3329_WGSL`).
        pub fn dispatch_ntt_mod3329(&self, coeffs: &[i64]) -> Result<Vec<i64>, WgpuError> {
            validate_ntt_len(coeffs.len()).map_err(WgpuError::DispatchFailed)?;
            let n = coeffs.len();
            let omega = mod_pow_3329(zeta_256(), (256 / n) as u64);
            self.dispatch_ntt_core(coeffs, omega)
        }

        /// Dispatch multi-stage inverse NTT modulo 3329 on GPU (`NTT_STAGE_MOD3329_WGSL`).
        pub fn dispatch_intt_mod3329(&self, evals: &[i64]) -> Result<Vec<i64>, WgpuError> {
            validate_ntt_len(evals.len()).map_err(WgpuError::DispatchFailed)?;
            let n = evals.len();
            let omega = mod_pow_3329(zeta_256(), (256 / n) as u64);
            let omega_inv = mod_pow_3329(omega, (n - 1) as u64);
            let mut out = self.dispatch_ntt_core(evals, omega_inv)?;
            let n_inv = mod_pow_3329(n as i64, (NTT_Q - 2) as u64);
            for x in &mut out {
                *x = (*x * n_inv) % NTT_Q;
            }
            Ok(out)
        }

        /// Dispatch Tier-B `AES_SBOX_SWEEP_WGSL` on GPU storage buffers and read back exact S-box bytes.
        pub fn dispatch_aes_sbox_sweep(&self, inputs: &[u8]) -> Result<Vec<u8>, WgpuError> {
            if inputs.is_empty() {
                return Ok(Vec::new());
            }

            let word_len = inputs.len().div_ceil(4);
            let mut in_words = vec![0u32; word_len];
            for (dst, chunk) in in_words.iter_mut().zip(inputs.chunks(4)) {
                let mut buf = [0u8; 4];
                buf[..chunk.len()].copy_from_slice(chunk);
                *dst = u32::from_le_bytes(buf);
            }

            let byte_len = (word_len * core::mem::size_of::<u32>()) as u64;
            let in_buf = self
                .device
                .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                    label: Some("aes_sbox_in"),
                    contents: bytemuck::cast_slice(&in_words),
                    usage: wgpu::BufferUsages::STORAGE,
                });
            let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
                label: Some("aes_sbox_out"),
                size: byte_len,
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
                mapped_at_creation: false,
            });

            let bgl = self.aes_sbox_sweep_pipeline.get_bind_group_layout(0);
            let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some("aes_sbox_bg"),
                layout: &bgl,
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: 0,
                        resource: in_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 1,
                        resource: out_buf.as_entire_binding(),
                    },
                ],
            });

            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("aes_sbox_encoder"),
                });
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("aes_sbox_pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&self.aes_sbox_sweep_pipeline);
                pass.set_bind_group(0, &bind_group, &[]);
                pass.dispatch_workgroups((word_len as u32).div_ceil(64), 1, 1);
            }

            let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
            let words = self.finish_and_read_u32s(encoder, &staging)?;

            let mut out = Vec::with_capacity(inputs.len());
            for &w in &words {
                out.extend_from_slice(&w.to_le_bytes());
            }
            out.truncate(inputs.len());
            Ok(out)
        }

        /// Dispatch Tier-B `ARX_CHACHA_QR_SWEEP_WGSL` on GPU storage buffers across 4-word states.
        pub fn dispatch_arx_qr_sweep(
            &self,
            states: &[[u32; 4]],
        ) -> Result<Vec<[u32; 4]>, WgpuError> {
            if states.is_empty() {
                return Ok(Vec::new());
            }

            let flat_in: Vec<u32> = states.iter().flat_map(|s| s.iter().copied()).collect();
            let byte_len = (flat_in.len() * core::mem::size_of::<u32>()) as u64;

            let in_buf = self
                .device
                .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                    label: Some("arx_qr_in"),
                    contents: bytemuck::cast_slice(&flat_in),
                    usage: wgpu::BufferUsages::STORAGE,
                });
            let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
                label: Some("arx_qr_out"),
                size: byte_len,
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
                mapped_at_creation: false,
            });

            let bgl = self.arx_qr_sweep_pipeline.get_bind_group_layout(0);
            let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some("arx_qr_bg"),
                layout: &bgl,
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: 0,
                        resource: in_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 1,
                        resource: out_buf.as_entire_binding(),
                    },
                ],
            });

            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("arx_qr_encoder"),
                });
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("arx_qr_pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&self.arx_qr_sweep_pipeline);
                pass.set_bind_group(0, &bind_group, &[]);
                pass.dispatch_workgroups((states.len() as u32).div_ceil(64), 1, 1);
            }

            let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
            let words = self.finish_and_read_u32s(encoder, &staging)?;
            Ok(words
                .chunks_exact(4)
                .map(|c| [c[0], c[1], c[2], c[3]])
                .collect())
        }
    }

    pub(super) fn global_wgpu_context() -> Result<&'static WgpuDeviceContext, &'static WgpuError> {
        static CTX: OnceLock<Result<WgpuDeviceContext, WgpuError>> = OnceLock::new();
        CTX.get_or_init(WgpuDeviceContext::try_init).as_ref()
    }
}

#[cfg(feature = "gpu-wgpu")]
pub use wgpu_backend::{validate_wgsl_shader, WgpuBackend, WgpuDeviceContext, WgpuError};

// ============================================================================
// Device-Aware Tier-A Dispatch APIs (`KernelConfig` -> `KernelOutcome`)
// ============================================================================

/// Device-aware batch XOR using `wgpu` when available (`gpu-wgpu`) or safe `pulp` SIMD CPU.
pub fn batch_xor(a: &[u8], b: &[u8], config: KernelConfig) -> KernelOutcome<Vec<u8>> {
    assert_eq!(
        a.len(),
        b.len(),
        "batch_xor requires equal-length slices (got {} vs {})",
        a.len(),
        b.len()
    );

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_batch_xor(a, b) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_xor_bytes(a, b),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}

/// Device-aware batch addition modulo 3329 using `wgpu` when available or safe `pulp` SIMD CPU.
pub fn batch_add_mod3329(a: &[u16], b: &[u16], config: KernelConfig) -> KernelOutcome<Vec<u16>> {
    assert_eq!(
        a.len(),
        b.len(),
        "batch_add_mod3329 requires equal-length slices (got {} vs {})",
        a.len(),
        b.len()
    );

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_batch_add_mod3329(a, b) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_batch_add_mod3329(a, b),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}

/// Device-aware forward NTT modulo 3329 using `wgpu` when available or parallel CPU Rayon.
pub fn ntt_mod3329(
    coeffs: &[i64],
    config: KernelConfig,
) -> Result<KernelOutcome<Vec<i64>>, String> {
    validate_ntt_len(coeffs.len())?;

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_ntt_mod3329(coeffs) {
                return Ok(KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                });
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    Ok(KernelOutcome {
        value: ntt_3329(coeffs)?,
        backend: ExecutionBackend::CpuRayon,
        warning,
    })
}

/// Device-aware inverse NTT modulo 3329 using `wgpu` when available or parallel CPU Rayon.
pub fn intt_mod3329(
    evals: &[i64],
    config: KernelConfig,
) -> Result<KernelOutcome<Vec<i64>>, String> {
    validate_ntt_len(evals.len())?;

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_intt_mod3329(evals) {
                return Ok(KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                });
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    Ok(KernelOutcome {
        value: intt_3329(evals)?,
        backend: ExecutionBackend::CpuRayon,
        warning,
    })
}

/// Device-aware Tier-B AES S-box batch sweep using `wgpu` (`AES_SBOX_SWEEP_WGSL`) when
/// available (`gpu-wgpu`) or constant-time `pulp` SIMD Boyar-Peralta CPU fallback.
pub fn batch_aes_sbox_sweep(inputs: &[u8], config: KernelConfig) -> KernelOutcome<Vec<u8>> {
    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_aes_sbox_sweep(inputs) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_bitslice_aes_sbox_batch(inputs),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}

/// Device-aware Tier-B ChaCha20 ARX quarter-round sweep using `wgpu` (`ARX_CHACHA_QR_SWEEP_WGSL`)
/// when available (`gpu-wgpu`) or safe `pulp` SIMD CPU fallback.
pub fn batch_arx_qr_sweep(
    states: &[[u32; 4]],
    config: KernelConfig,
) -> KernelOutcome<Vec<[u32; 4]>> {
    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_arx_qr_sweep(states) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_arx_chacha_qr_sweep(states),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}

// ============================================================================
// Core NTT, Merkle Tree, and Batch EC Scalar Multiplication Kernels
// ============================================================================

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
    let mode = DeviceMode::parse(device)?;
    let outcome = ntt_mod3329(coeffs, KernelConfig { device: mode })?;
    Ok((outcome.value, outcome.warning))
}

/// Device-aware inverse NTT over Z_3329 returning `(result, optional_gpu_fallback_warning)`.
pub fn intt_3329_with_device(
    evals: &[i64],
    device: &str,
) -> Result<(Vec<i64>, Option<String>), String> {
    let mode = DeviceMode::parse(device)?;
    let outcome = intt_mod3329(evals, KernelConfig { device: mode })?;
    Ok((outcome.value, outcome.warning))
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

use super::config::NTT_Q_U16;
use pulp::{Arch, Simd, WithSimd};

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

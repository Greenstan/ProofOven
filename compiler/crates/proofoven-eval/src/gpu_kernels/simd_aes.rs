use pulp::{Arch, Scalar, Simd, WithSimd};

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

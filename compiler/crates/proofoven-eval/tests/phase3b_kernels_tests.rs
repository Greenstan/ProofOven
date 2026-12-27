use num_bigint::BigInt;
use proofoven_eval::gpu_kernels::{
    batch_add_mod3329, batch_ec_mul_p256, batch_ec_mul_p256_with_device, batch_ec_mul_ristretto,
    batch_ec_mul_ristretto_with_device, batch_xor, intt_3329, intt_3329_with_device,
    merkle_root_blake3, merkle_root_blake3_with_device, mod_pow_3329, ntt_3329,
    ntt_3329_with_device, ntt_mod3329, simd_arch_name, simd_batch_add_mod3329,
    simd_batch_sub_mod3329, simd_bitslice_aes_sbox_batch, simd_walsh_hadamard_u32, simd_xor_bytes,
    zeta_256, ExecutionBackend, KernelConfig, GPU_FALLBACK_WARNING, NTT_Q,
};
use proofoven_eval::stdlib::crypto::{curve_generator, ec_scalar_mul};
use proofoven_eval::stdlib::values_equal;
use proofoven_eval::{roast_file, EvalOptions, Value};
use proofoven_syntax::parse;

/// Standard NIST FIPS 197 AES S-box lookup table (for reference parity verification only).
const FIPS197_AES_SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

#[test]
fn zeta_256_is_primitive_256th_root_mod_3329() {
    let z = zeta_256();
    assert_eq!(
        mod_pow_3329(z, 128),
        NTT_Q - 1,
        "zeta_256^128 must be -1 mod 3329"
    );
    assert_eq!(mod_pow_3329(z, 256), 1, "zeta_256^256 must be 1 mod 3329");
    for k in [1u64, 2, 4, 8, 16, 32, 64, 128] {
        assert_ne!(mod_pow_3329(z, k), 1, "zeta_256^{k} must not be 1");
    }
}

#[test]
fn ntt_intt_roundtrip_all_supported_lengths() {
    for &n in &[2usize, 4, 8, 16, 32, 64, 128, 256] {
        let coeffs: Vec<i64> = (0..n)
            .map(|i| ((i as i64 * 137 + 41) % NTT_Q) - if i % 5 == 0 { NTT_Q } else { 0 })
            .collect();
        let expected: Vec<i64> = coeffs.iter().map(|&x| x.rem_euclid(NTT_Q)).collect();

        let evals = ntt_3329(&coeffs).expect("ntt_3329 should succeed");
        assert_eq!(evals.len(), n);
        let recovered = intt_3329(&evals).expect("intt_3329 should succeed");
        assert_eq!(recovered, expected, "round-trip mismatch for n={n}");
    }

    assert!(ntt_3329(&[1]).is_err());
    assert!(ntt_3329(&[1, 2, 3]).is_err());
    assert!(ntt_3329(&vec![1; 512]).is_err());
}

#[test]
fn ntt_cyclic_convolution_property_mod_3329() {
    for &n in &[4usize, 16, 64, 256] {
        let a: Vec<i64> = (0..n).map(|i| (i as i64 * 73 + 5) % NTT_Q).collect();
        let b: Vec<i64> = (0..n).map(|i| (i as i64 * 211 + 19) % NTT_Q).collect();

        // Direct O(n^2) cyclic convolution mod 3329.
        let mut expected = vec![0i64; n];
        for i in 0..n {
            for j in 0..n {
                let k = (i + j) % n;
                expected[k] = (expected[k] + a[i] * b[j]) % NTT_Q;
            }
        }

        let fa = ntt_3329(&a).unwrap();
        let fb = ntt_3329(&b).unwrap();
        let pointwise: Vec<i64> = fa
            .iter()
            .zip(fb.iter())
            .map(|(&x, &y)| (x * y) % NTT_Q)
            .collect();
        let conv = intt_3329(&pointwise).unwrap();

        assert_eq!(conv, expected, "cyclic convolution mismatch for n={n}");
    }
}

#[test]
fn merkle_root_determinism_and_tamper_sensitivity() {
    // Empty leaves -> blake3::hash(b"")
    let empty_root = merkle_root_blake3(&[]);
    assert_eq!(empty_root, blake3::hash(b"").as_bytes().to_vec());

    // Odd count (5 leaves) -> deterministic & tamper-sensitive
    let leaves: Vec<Vec<u8>> = (0..5u8)
        .map(|i| format!("tx-leaf-{i}").into_bytes())
        .collect();
    let root1 = merkle_root_blake3(&leaves);
    let root2 = merkle_root_blake3(&leaves);
    assert_eq!(root1.len(), 32);
    assert_eq!(root1, root2);

    // Flip 1 bit in each leaf and ensure the root changes
    for idx in 0..leaves.len() {
        let mut tampered = leaves.clone();
        tampered[idx][0] ^= 0x01;
        let tampered_root = merkle_root_blake3(&tampered);
        assert_ne!(
            root1, tampered_root,
            "tampering leaf {idx} must change Merkle root"
        );
    }

    // Domain separation: 1-leaf tree != raw blake3(leaf)
    let single = merkle_root_blake3(&[b"hello".to_vec()]);
    assert_ne!(single, blake3::hash(b"hello").as_bytes().to_vec());
}

#[test]
fn batch_ec_mul_parity_with_sequential_scalar_mul() {
    let scalars: Vec<BigInt> = (1u64..=16)
        .map(|k| BigInt::from(k * 997 + 13))
        .collect();

    // P-256 parity
    let g_p256 = curve_generator("P256");
    let seq_p256: Vec<Value> = scalars
        .iter()
        .map(|s| ec_scalar_mul(&g_p256, s).unwrap())
        .collect();
    let par_p256 = batch_ec_mul_p256(&scalars);
    assert_eq!(par_p256.len(), seq_p256.len());
    for (i, (a, b)) in par_p256.iter().zip(seq_p256.iter()).enumerate() {
        assert!(values_equal(a, b), "P256 mismatch at index {i}");
    }

    // Ristretto255 parity
    let g_ris = curve_generator("Ristretto255");
    let seq_ris: Vec<Value> = scalars
        .iter()
        .map(|s| ec_scalar_mul(&g_ris, s).unwrap())
        .collect();
    let par_ris = batch_ec_mul_ristretto(&scalars);
    assert_eq!(par_ris.len(), seq_ris.len());
    for (i, (a, b)) in par_ris.iter().zip(seq_ris.iter()).enumerate() {
        assert!(values_equal(a, b), "Ristretto255 mismatch at index {i}");
    }
}

#[test]
fn gpu_device_fallback_warning_and_bit_parity() {
    let coeffs = vec![1, 2, 3, 4, 5, 6, 7, 8];
    let (cpu_ntt, cpu_warn) = ntt_3329_with_device(&coeffs, "cpu").unwrap();
    let cpu_outcome = ntt_mod3329(&coeffs, KernelConfig::cpu()).unwrap();
    assert_eq!(cpu_outcome.backend, ExecutionBackend::CpuRayon);
    assert!(cpu_outcome.warning.is_none());
    assert_eq!(cpu_outcome.value, cpu_ntt);

    let (gpu_ntt, gpu_warn) = ntt_3329_with_device(&coeffs, "gpu").unwrap();
    assert!(cpu_warn.is_none());
    assert_eq!(cpu_ntt, gpu_ntt);

    #[cfg(not(feature = "gpu-wgpu"))]
    assert_eq!(gpu_warn.as_deref(), Some(GPU_FALLBACK_WARNING));
    #[cfg(feature = "gpu-wgpu")]
    if proofoven_eval::gpu_kernels::WgpuDeviceContext::try_init().is_ok() {
        assert!(gpu_warn.is_none());
    } else {
        assert_eq!(gpu_warn.as_deref(), Some(GPU_FALLBACK_WARNING));
    }

    let (cpu_intt, _) = intt_3329_with_device(&cpu_ntt, "auto").unwrap();
    let (gpu_intt, gpu_warn2) = intt_3329_with_device(&gpu_ntt, "GPU").unwrap();
    #[cfg(not(feature = "gpu-wgpu"))]
    assert_eq!(gpu_warn2.as_deref(), Some(GPU_FALLBACK_WARNING));
    #[cfg(feature = "gpu-wgpu")]
    if proofoven_eval::gpu_kernels::WgpuDeviceContext::try_init().is_ok() {
        assert!(gpu_warn2.is_none());
    } else {
        assert_eq!(gpu_warn2.as_deref(), Some(GPU_FALLBACK_WARNING));
    }
    assert_eq!(cpu_intt, gpu_intt);
    assert_eq!(gpu_intt, coeffs);

    let leaves = vec![b"a".to_vec(), b"b".to_vec(), b"c".to_vec()];
    let (cpu_m, m_warn_cpu) = merkle_root_blake3_with_device(&leaves, "cpu");
    let (gpu_m, m_warn_gpu) = merkle_root_blake3_with_device(&leaves, "gpu");
    assert!(m_warn_cpu.is_none());
    assert_eq!(m_warn_gpu.as_deref(), Some(GPU_FALLBACK_WARNING));
    assert_eq!(cpu_m, gpu_m);

    let scalars = vec![BigInt::from(3u32), BigInt::from(7u32)];
    let (cpu_p, _) = batch_ec_mul_p256_with_device(&scalars, "cpu");
    let (gpu_p, p_warn) = batch_ec_mul_p256_with_device(&scalars, "gpu");
    assert_eq!(p_warn.as_deref(), Some(GPU_FALLBACK_WARNING));
    assert_eq!(cpu_p, gpu_p);

    let (cpu_r, _) = batch_ec_mul_ristretto_with_device(&scalars, "cpu");
    let (gpu_r, r_warn) = batch_ec_mul_ristretto_with_device(&scalars, "gpu");
    assert_eq!(r_warn.as_deref(), Some(GPU_FALLBACK_WARNING));
    assert_eq!(cpu_r, gpu_r);
}

#[test]
fn oven_stdlib_builtins_globals_and_namespaces_with_gpu_fallback() {
    let src = r#"
let a = [1, 2, 3, 4, 5, 6, 7, 8]
let fa = ntt(a)
let ra = intt(fa)
assert(ra == a)

let fa2 = std.poly.ntt(a)
let ra2 = std.poly.intt(fa2)
assert(ra2 == a)
assert(fa == fa2)

let r1 = merkle_root(["leaf0", "leaf1", "leaf2"])
let r2 = std.crypto.merkle_root(["leaf0", "leaf1", "leaf2"])
assert(r1 == r2)

let pts1 = batch_ec_mul(P256, [3, 5, 7])
let pts2 = batch_ec_mul("P256", [3, 5, 7])
let pts3 = std.ec.batch_ec_mul(P256, [3, 5, 7])
assert(pts1 == pts2)
assert(pts2 == pts3)

let ris1 = batch_ec_mul(Ristretto255, [2, 4])
let ris2 = std.ec.batch_ec_mul("Ristretto255", [2, 4])
assert(ris1 == ris2)
true
"#;

    let ast = parse(src).expect("parse should succeed");

    let mut cpu_opts = EvalOptions::default();
    cpu_opts.device = "cpu".to_string();
    let cpu_rep = roast_file(&ast, cpu_opts).expect("cpu roast should succeed");
    assert_eq!(cpu_rep.last_value, Value::Bool(true));
    assert!(cpu_rep.warnings.is_empty());

    let mut gpu_opts = EvalOptions::default();
    gpu_opts.device = "gpu".to_string();
    let gpu_rep = roast_file(&ast, gpu_opts).expect("gpu roast should succeed");
    assert_eq!(gpu_rep.last_value, Value::Bool(true));
    assert!(
        gpu_rep
            .warnings
            .iter()
            .any(|w| w.contains("W_GPU_FALLBACK_CPU")),
        "expected W_GPU_FALLBACK_CPU warning in report.warnings, got: {:?}",
        gpu_rep.warnings
    );
    assert!(
        gpu_rep
            .logs
            .iter()
            .any(|w| w.contains("W_GPU_FALLBACK_CPU")),
        "expected W_GPU_FALLBACK_CPU in report.logs, got: {:?}",
        gpu_rep.logs
    );
}

#[test]
fn simd_xor_and_mod3329_parity_across_unaligned_and_large_lengths() {
    let arch = simd_arch_name();
    assert!(!arch.is_empty(), "simd_arch_name must be non-empty");
    eprintln!("active pulp SIMD arch: {arch}");

    let lengths = [0usize, 1, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 1023, 4096];

    for &len in &lengths {
        // 1. SIMD XOR parity
        let a_bytes: Vec<u8> = (0..len)
            .map(|i| ((i * 131 + 17) & 0xFF) as u8)
            .collect();
        let b_bytes: Vec<u8> = (0..len)
            .map(|i| ((i * 59 + 223) & 0xFF) as u8)
            .collect();
        let expected_xor: Vec<u8> = a_bytes
            .iter()
            .zip(b_bytes.iter())
            .map(|(&x, &y)| x ^ y)
            .collect();
        let got_xor = simd_xor_bytes(&a_bytes, &b_bytes);
        assert_eq!(got_xor, expected_xor, "simd_xor_bytes mismatch for len={len}");

        // Verify CPU KernelConfig path matches bit-for-bit
        let outcome = batch_xor(&a_bytes, &b_bytes, KernelConfig::cpu());
        assert_eq!(outcome.backend, ExecutionBackend::CpuSimd);
        assert!(outcome.warning.is_none());
        assert_eq!(outcome.value, expected_xor);

        // 2. SIMD mod-3329 add/sub parity on canonical [0, 3329) and arbitrary u16 inputs (up to u16::MAX)
        let a_u16: Vec<u16> = (0..len)
            .map(|i| match i % 7 {
                0 => 0,
                1 => 3328,
                2 => 3329,
                3 => 6657,
                4 => u16::MAX,
                _ => ((i * 977 + 31) % 65536) as u16,
            })
            .collect();
        let b_u16: Vec<u16> = (0..len)
            .map(|i| match i % 5 {
                0 => 0,
                1 => 3328,
                2 => 53264, // 16 * 3329
                _ => ((i * 419 + 2111) % 65536) as u16,
            })
            .collect();

        let expected_add: Vec<u16> = a_u16
            .iter()
            .zip(b_u16.iter())
            .map(|(&x, &y)| (((x as u32) + (y as u32)) % 3329) as u16)
            .collect();
        let expected_sub: Vec<u16> = a_u16
            .iter()
            .zip(b_u16.iter())
            .map(|(&x, &y)| {
                let rx = (x % 3329) as i32;
                let ry = (y % 3329) as i32;
                (rx - ry).rem_euclid(3329) as u16
            })
            .collect();

        let got_add = simd_batch_add_mod3329(&a_u16, &b_u16);
        let got_sub = simd_batch_sub_mod3329(&a_u16, &b_u16);
        assert_eq!(
            got_add, expected_add,
            "simd_batch_add_mod3329 mismatch for len={len}"
        );
        assert_eq!(
            got_sub, expected_sub,
            "simd_batch_sub_mod3329 mismatch for len={len}"
        );

        // Verify add + sub roundtrip on canonical values: (a + b) - b == a (mod 3329)
        let roundtrip = simd_batch_sub_mod3329(&got_add, &b_u16);
        let canonical_a: Vec<u16> = a_u16.iter().map(|&x| x % 3329).collect();
        assert_eq!(
            roundtrip, canonical_a,
            "mod-3329 add/sub roundtrip mismatch for len={len}"
        );

        let add_cpu = batch_add_mod3329(&a_u16, &b_u16, KernelConfig::cpu());
        assert_eq!(add_cpu.backend, ExecutionBackend::CpuSimd);
        assert!(add_cpu.warning.is_none());
        assert_eq!(add_cpu.value, expected_add);
    }
}

#[test]
fn simd_bitslice_aes_sbox_matches_fips197_exhaustive_and_10k_batch() {
    // Exhaustive check across all 256 byte inputs 0x00..=0xFF
    let all_inputs: Vec<u8> = (0u8..=255u8).collect();
    let all_outputs = simd_bitslice_aes_sbox_batch(&all_inputs);
    assert_eq!(all_outputs.len(), 256);
    for x in 0..256 {
        assert_eq!(
            all_outputs[x], FIPS197_AES_SBOX[x],
            "AES S-box mismatch at input 0x{x:02x}: got 0x{:02x}, expected 0x{:02x}",
            all_outputs[x], FIPS197_AES_SBOX[x]
        );
    }

    // Unaligned tail lengths (including empty, <64, 64, 65, 255, 256, 257)
    for &len in &[0usize, 1, 7, 63, 64, 65, 127, 128, 129, 255, 256, 257] {
        let inp: Vec<u8> = (0..len).map(|i| ((i * 37 + 11) & 0xFF) as u8).collect();
        let expected: Vec<u8> = inp.iter().map(|&b| FIPS197_AES_SBOX[b as usize]).collect();
        let got = simd_bitslice_aes_sbox_batch(&inp);
        assert_eq!(got, expected, "bitslice AES S-box mismatch for len={len}");
    }

    // 10,000-byte batch parity
    let batch_10k: Vec<u8> = (0..10_000usize)
        .map(|i| ((i * 73 + 19) ^ (i >> 3)) as u8)
        .collect();
    let expected_10k: Vec<u8> = batch_10k
        .iter()
        .map(|&b| FIPS197_AES_SBOX[b as usize])
        .collect();
    let got_10k = simd_bitslice_aes_sbox_batch(&batch_10k);
    assert_eq!(got_10k, expected_10k, "10k-byte bitslice AES S-box mismatch");
}

#[test]
fn simd_walsh_hadamard_involution_and_aes_lat_max_bias() {
    // 1. Involution property: WHT(WHT(v)) == N * v
    for &n in &[1usize, 2, 4, 8, 16, 64, 256, 1024] {
        let orig: Vec<i64> = (0..n)
            .map(|i| ((i as i64 * 29 + 7) % 19) - 9)
            .collect();
        let mut buf = orig.clone();
        simd_walsh_hadamard_u32(&mut buf);
        simd_walsh_hadamard_u32(&mut buf);
        let expected: Vec<i64> = orig.iter().map(|&x| x * (n as i64)).collect();
        assert_eq!(buf, expected, "WHT involution mismatch for n={n}");
    }

    // 2. Exact AES S-box LAT max bias = 16 (max |W(alpha, beta)| = 32 -> bias = 32 / 2 = 16)
    let all_inputs: Vec<u8> = (0u8..=255u8).collect();
    let sbox = simd_bitslice_aes_sbox_batch(&all_inputs);

    let mut max_bias: i64 = 0;
    for beta in 1u8..=255u8 {
        let mut walsh = [0i64; 256];
        for x in 0..256usize {
            let parity = (beta & sbox[x]).count_ones() & 1;
            walsh[x] = if parity == 0 { 1 } else { -1 };
        }
        simd_walsh_hadamard_u32(&mut walsh);
        // For non-zero beta, alpha = 0 must be 0 (balanced output bit of bijective S-box).
        assert_eq!(walsh[0], 0, "bijective AES S-box must have W(0, {beta}) == 0");
        for &w in &walsh[1..256] {
            let bias = w.abs() / 2;
            if bias > max_bias {
                max_bias = bias;
            }
        }
    }
    assert_eq!(
        max_bias, 16,
        "NIST FIPS 197 AES S-box exact max LAT bias must be 16"
    );
}

#[cfg(feature = "gpu-wgpu")]
#[test]
fn wgpu_wgsl_shaders_validate_and_dispatch_or_fallback_cleanly() {
    use proofoven_eval::gpu_kernels::{
        validate_wgsl_shader, WgpuDeviceContext, WgpuError, BATCH_ADD_MOD3329_WGSL,
        BATCH_XOR_WGSL, MERKLE_PAIR_HASH_WGSL, NTT_BUTTERFLY_MOD3329_WGSL,
        NTT_STAGE_MOD3329_WGSL,
    };

    // 1. Parse, validate, and lower EVERY WGSL compute shader via `naga` (even if headless!).
    const SPIRV_MAGIC: u32 = 0x0723_0203;
    let shaders = [
        ("BATCH_XOR_WGSL", BATCH_XOR_WGSL),
        ("BATCH_ADD_MOD3329_WGSL", BATCH_ADD_MOD3329_WGSL),
        ("NTT_STAGE_MOD3329_WGSL", NTT_STAGE_MOD3329_WGSL),
        ("NTT_BUTTERFLY_MOD3329_WGSL", NTT_BUTTERFLY_MOD3329_WGSL),
        ("MERKLE_PAIR_HASH_WGSL", MERKLE_PAIR_HASH_WGSL),
    ];
    for (name, src) in shaders {
        let spv = validate_wgsl_shader(src)
            .unwrap_or_else(|e| panic!("WGSL shader {name} failed naga validation: {e}"));
        assert!(
            spv.len() > 5 && spv[0] == SPIRV_MAGIC,
            "shader {name} did not emit valid SPIR-V header"
        );
        eprintln!("validated WGSL shader {name}: {} SPIR-V words", spv.len());
    }

    // 2. Probe runtime wgpu adapter and dispatch or verify graceful W_GPU_FALLBACK_CPU parity.
    match WgpuDeviceContext::try_init() {
        Ok(ctx) => {
            let info = ctx.adapter_info();
            eprintln!(
                "wgpu adapter active: name={:?}, backend={:?}, device_type={:?}, fallback={}",
                info.name,
                info.backend,
                info.device_type,
                ctx.is_fallback_adapter()
            );

            // Real GPU dispatch parity for batch XOR (unaligned & large lengths)
            for &len in &[0usize, 1, 7, 17, 65, 1023, 4096] {
                let a: Vec<u8> = (0..len).map(|i| ((i * 53 + 9) & 0xFF) as u8).collect();
                let b: Vec<u8> = (0..len).map(|i| ((i * 97 + 141) & 0xFF) as u8).collect();
                let cpu = simd_xor_bytes(&a, &b);
                let gpu = ctx
                    .dispatch_batch_xor(&a, &b)
                    .expect("GPU dispatch_batch_xor must succeed");
                assert_eq!(gpu, cpu, "GPU/CPU batch_xor mismatch for len={len}");

                let outcome = batch_xor(&a, &b, KernelConfig::gpu());
                assert_eq!(outcome.backend, ExecutionBackend::WgpuGpu);
                assert!(outcome.warning.is_none());
                assert_eq!(outcome.value, cpu);
            }

            // Real GPU dispatch parity for batch add mod 3329
            for &len in &[0usize, 1, 15, 64, 257, 1024] {
                let a: Vec<u16> = (0..len).map(|i| ((i * 313 + 7) % 65536) as u16).collect();
                let b: Vec<u16> = (0..len).map(|i| ((i * 701 + 29) % 65536) as u16).collect();
                let cpu = simd_batch_add_mod3329(&a, &b);
                let gpu = ctx
                    .dispatch_batch_add_mod3329(&a, &b)
                    .expect("GPU dispatch_batch_add_mod3329 must succeed");
                assert_eq!(gpu, cpu, "GPU/CPU batch_add_mod3329 mismatch for len={len}");

                let outcome = batch_add_mod3329(&a, &b, KernelConfig::gpu());
                assert_eq!(outcome.backend, ExecutionBackend::WgpuGpu);
                assert!(outcome.warning.is_none());
                assert_eq!(outcome.value, cpu);
            }

            // Real GPU dispatch parity for multi-stage forward + inverse NTT mod 3329
            for &n in &[2usize, 4, 8, 16, 32, 64, 128, 256] {
                let coeffs: Vec<i64> = (0..n)
                    .map(|i| ((i as i64 * 179 + 23) % NTT_Q) - if i % 4 == 0 { NTT_Q } else { 0 })
                    .collect();
                let cpu_ntt = ntt_3329(&coeffs).unwrap();
                let gpu_ntt = ctx
                    .dispatch_ntt_mod3329(&coeffs)
                    .expect("GPU dispatch_ntt_mod3329 must succeed");
                assert_eq!(gpu_ntt, cpu_ntt, "GPU/CPU NTT mismatch for n={n}");

                let cpu_intt = intt_3329(&cpu_ntt).unwrap();
                let gpu_intt = ctx
                    .dispatch_intt_mod3329(&gpu_ntt)
                    .expect("GPU dispatch_intt_mod3329 must succeed");
                assert_eq!(gpu_intt, cpu_intt, "GPU/CPU INTT mismatch for n={n}");

                let outcome = ntt_mod3329(&coeffs, KernelConfig::gpu()).unwrap();
                assert_eq!(outcome.backend, ExecutionBackend::WgpuGpu);
                assert!(outcome.warning.is_none());
                assert_eq!(outcome.value, cpu_ntt);
            }
        }
        Err(WgpuError::WgpuUnavailable(reason)) => {
            eprintln!("no wgpu adapter on host (expected on headless Linux): {reason}");

            let a = vec![0xAAu8; 257];
            let b = vec![0x55u8; 257];
            let xor_out = batch_xor(&a, &b, KernelConfig::gpu());
            assert_eq!(xor_out.backend, ExecutionBackend::CpuSimd);
            assert_eq!(xor_out.warning.as_deref(), Some(GPU_FALLBACK_WARNING));
            assert_eq!(xor_out.value, simd_xor_bytes(&a, &b));

            let coeffs: Vec<i64> = (0..64).map(|i| (i * 41 + 3) % NTT_Q).collect();
            let ntt_out = ntt_mod3329(&coeffs, KernelConfig::gpu()).unwrap();
            assert_eq!(ntt_out.backend, ExecutionBackend::CpuRayon);
            assert_eq!(ntt_out.warning.as_deref(), Some(GPU_FALLBACK_WARNING));
            assert_eq!(ntt_out.value, ntt_3329(&coeffs).unwrap());

            // Auto mode silently falls back with no warning.
            let auto_out = ntt_mod3329(&coeffs, KernelConfig::auto()).unwrap();
            assert_eq!(auto_out.backend, ExecutionBackend::CpuRayon);
            assert!(auto_out.warning.is_none());
            assert_eq!(auto_out.value, ntt_out.value);
        }
        Err(WgpuError::DispatchFailed(e)) => {
            panic!("unexpected DispatchFailed during try_init: {e}");
        }
    }
}

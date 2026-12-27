use num_bigint::BigInt;
use proofoven_eval::gpu_kernels::{
    batch_ec_mul_p256, batch_ec_mul_p256_with_device, batch_ec_mul_ristretto,
    batch_ec_mul_ristretto_with_device, intt_3329, intt_3329_with_device, merkle_root_blake3,
    merkle_root_blake3_with_device, mod_pow_3329, ntt_3329, ntt_3329_with_device, zeta_256,
    GPU_FALLBACK_WARNING, NTT_Q,
};
use proofoven_eval::stdlib::crypto::{curve_generator, ec_scalar_mul};
use proofoven_eval::stdlib::values_equal;
use proofoven_eval::{roast_file, EvalOptions, Value};
use proofoven_syntax::parse;

#[test]
fn zeta_256_is_primitive_256th_root_mod_3329() {
    let z = zeta_256();
    assert_eq!(mod_pow_3329(z, 128), NTT_Q - 1, "zeta_256^128 must be -1 mod 3329");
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
    let (gpu_ntt, gpu_warn) = ntt_3329_with_device(&coeffs, "gpu").unwrap();
    assert!(cpu_warn.is_none());
    assert_eq!(gpu_warn.as_deref(), Some(GPU_FALLBACK_WARNING));
    assert_eq!(cpu_ntt, gpu_ntt);

    let (cpu_intt, _) = intt_3329_with_device(&cpu_ntt, "auto").unwrap();
    let (gpu_intt, gpu_warn2) = intt_3329_with_device(&gpu_ntt, "GPU").unwrap();
    assert_eq!(gpu_warn2.as_deref(), Some(GPU_FALLBACK_WARNING));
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

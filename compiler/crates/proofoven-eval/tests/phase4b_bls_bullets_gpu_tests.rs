use proofoven_eval::gpu_kernels::{
    batch_aes_sbox_sweep, batch_arx_qr_sweep, simd_arx_chacha_qr_sweep,
    simd_bitslice_aes_sbox_batch, ExecutionBackend, KernelConfig, GPU_FALLBACK_WARNING,
};
use proofoven_eval::stdlib::crypto::{sigma_prove_ipa, sigma_verify_ipa};
use proofoven_eval::stdlib::meta::lookup_primitive_meta;
use proofoven_eval::{run_tests, EvalOptions, Value};
use proofoven_syntax::parse;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn scalar_chacha_qr(mut s: [u32; 4]) -> [u32; 4] {
    s[0] = s[0].wrapping_add(s[1]);
    s[3] = (s[3] ^ s[0]).rotate_left(16);
    s[2] = s[2].wrapping_add(s[3]);
    s[1] = (s[1] ^ s[2]).rotate_left(12);
    s[0] = s[0].wrapping_add(s[1]);
    s[3] = (s[3] ^ s[0]).rotate_left(8);
    s[2] = s[2].wrapping_add(s[3]);
    s[1] = (s[1] ^ s[2]).rotate_left(7);
    s
}

#[test]
fn bls12_381_real_pairing_bilinearity_non_degeneracy_and_bls_signatures() {
    let meta = lookup_primitive_meta("BLS12_381").expect("BLS12_381 meta");
    assert!(
        !meta.assumptions.contains("Symbolic Mock") && !meta.standards.contains("Symbolic Mock"),
        "BLS12_381 meta must reflect concrete ark-bls12-381 pairings"
    );

    let ast = parse_ok(
        r#"
test "bls12_381 concrete type-3 pairings and BLS signatures":
  g1 = BLS12_381.g1()
  g2 = BLS12_381.g2()
  assert(g1 == BLS12_381.generator_g1())
  assert(g2 == BLS12_381.generator_g2())
  assert(BLS12_381.is_on_curve(g1))
  assert(BLS12_381.is_on_curve(g2))
  assert(len(g1.bytes) == 48)
  assert(len(g2.bytes) == 96)

  // Non-degeneracy: e(G1, G2) != 1_GT
  gt_gen = BLS12_381.pair(g1, g2)
  assert(len(gt_gen.bytes) == 576)
  assert(gt_gen != BLS12_381.gt_identity())
  assert(!BLS12_381.is_gt_identity(gt_gen))
  assert(BLS12_381.is_gt_identity(BLS12_381.pair(BLS12_381.identity_g1(), g2)))

  // Bilinearity: e(a * G1, b * G2) == e(G1, G2)^(a * b)
  a = 123456789
  b = 987654321
  a_g1 = BLS12_381.scalar_mul_g1(g1, a)
  b_g2 = BLS12_381.scalar_mul_g2(g2, b)
  lhs = BLS12_381.pair(a_g1, b_g2)
  rhs = BLS12_381.gt_pow(gt_gen, a * b)
  assert(lhs == rhs)
  assert(BLS12_381.pairing(BLS12_381.G1 * a, BLS12_381.G2 * b) == rhs)

  // Additivity in G1: e((a + b) * G1, G2) == e(a * G1, G2) * e(b * G1, G2)
  ab_g1 = BLS12_381.add_g1(a_g1, BLS12_381.scalar_mul_g1(g1, b))
  assert(BLS12_381.pair(ab_g1, g2) == BLS12_381.gt_mul(BLS12_381.pair(a_g1, g2), BLS12_381.pair(BLS12_381.scalar_mul_g1(g1, b), g2)))

  // Additivity in G2: e(G1, (a + b) * G2) == e(G1, a * G2) * e(G1, b * G2)
  ab_g2 = BLS12_381.add_g2(BLS12_381.scalar_mul_g2(g2, a), b_g2)
  assert(BLS12_381.pair(g1, ab_g2) == BLS12_381.gt_mul(BLS12_381.pair(g1, BLS12_381.scalar_mul_g2(g2, a)), BLS12_381.pair(g1, b_g2)))

  // pairing_check
  assert(BLS12_381.pairing_check(a_g1, b_g2, BLS12_381.scalar_mul_g1(g1, a * b), g2))
  assert(!BLS12_381.pairing_check(a_g1, b_g2, BLS12_381.scalar_mul_g1(g1, a * b + 1), g2))

  // Real BLS short signature: e(sig, G2) == e(H(m), pk)
  sk = 424242424242
  pk = BLS12_381.scalar_mul_g2(g2, sk)
  msg = "ProofOven Phase 4B concrete BLS12-381 signature"
  h_m = BLS12_381.hash_to_g1(msg)
  assert(BLS12_381.is_on_curve(h_m))
  sig = BLS12_381.sign(sk, msg)
  assert(BLS12_381.verify(pk, msg, sig))

  // Tampered message, wrong public key, wrong signature, and identity pk must all fail
  assert(!BLS12_381.verify(pk, "tampered message", sig))
  wrong_pk = BLS12_381.scalar_mul_g2(g2, sk + 1)
  assert(!BLS12_381.verify(wrong_pk, msg, sig))
  tampered_sig = BLS12_381.add_g1(sig, g1)
  assert(!BLS12_381.verify(pk, msg, tampered_sig))
  assert(!BLS12_381.verify(BLS12_381.identity_g2(), msg, sig))
  // Invalid raw compressed bytes (subgroup/curve check failure) must fail verify
  assert(!BLS12_381.verify(pk, msg, Hex("deadbeef")))
"#,
    );

    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run BLS12-381 tests");
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].passed, "BLS12-381 test failed: {:?}", outcomes[0].error);
}

#[test]
fn sigma_bullets_real_schnorr_and_ipa_prove_verify_and_tamper_rejection() {
    let meta = lookup_primitive_meta("SigmaBullets").expect("SigmaBullets meta");
    assert!(
        !meta.assumptions.contains("Symbolic Mock") && !meta.standards.contains("Symbolic Mock"),
        "SigmaBullets meta must reflect concrete Ristretto255 Schnorr + IPA"
    );

    // 1. End-to-end ProofOven language tests for SigmaBullets Schnorr, Pedersen, and 8-element IPA
    let ast = parse_ok(
        r#"
test "sigma_bullets concrete ristretto255 schnorr, pedersen, and 8-element IPA":
  // Pedersen homomorphic commitment: Commit(v1, r1) + Commit(v2, r2) == Commit(v1 + v2, r1 + r2)
  c1 = SigmaBullets.pedersen_commit(17, 1001)
  c2 = SigmaBullets.pedersen_commit(25, 2002)
  c12 = SigmaBullets.pedersen_commit(42, 3003)
  assert(Ristretto255.is_on_curve(c1))
  assert(Ristretto255.is_on_curve(c2))
  assert(c1 + c2 == c12)

  // Concrete Ristretto255 Schnorr Sigma proof (3-arg and 2-arg)
  pi3 = SigmaBullets.prove("auth/v1", "statement-alpha", 987654321)
  assert(SigmaBullets.verify("auth/v1", "statement-alpha", pi3))
  assert(!SigmaBullets.verify("auth/v1", "statement-beta", pi3))
  assert(!SigmaBullets.verify("auth/v2", "statement-alpha", pi3))

  pi2 = SigmaBullets.prove("stmt-2arg", 12345)
  assert(SigmaBullets.verify("stmt-2arg", pi2))
  assert(!SigmaBullets.verify("stmt-wrong", pi2))

  // Concrete 8-element Bulletproofs-style Inner-Product Argument (IPA)
  a = [1, 2, 3, 4, 5, 6, 7, 8]
  b = [8, 7, 6, 5, 4, 3, 2, 1]
  ipa = SigmaBullets.prove_ipa(a, b)
  assert(ipa.n == 8)
  assert(len(ipa.L) == 3)
  assert(len(ipa.R) == 3)
  assert(ipa.inner_product == 120)
  assert(SigmaBullets.verify_ipa(ipa))
  assert(SigmaBullets.verify_ipa(ipa.commitment, ipa))
"#,
    );

    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run SigmaBullets tests");
    assert_eq!(outcomes.len(), 1);
    assert!(
        outcomes[0].passed,
        "SigmaBullets test failed: {:?}",
        outcomes[0].error
    );

    // 2. Direct byte-level tamper rejection tests on IPA proofs (commitment, L_i, R_i, a_final, b_final)
    let a_vec: Vec<num_bigint::BigInt> = (1..=8).map(num_bigint::BigInt::from).collect();
    let b_vec: Vec<num_bigint::BigInt> = (1..=8).rev().map(num_bigint::BigInt::from).collect();
    let ipa = sigma_prove_ipa(&a_vec, &b_vec).expect("prove_ipa 8-element");
    assert!(sigma_verify_ipa(&ipa, None).expect("verify valid ipa"));

    let Value::Map(orig_map) = &ipa else {
        panic!("expected IPAProof map");
    };

    // Tamper commitment byte
    let mut bad_commit = orig_map.clone();
    if let Some(Value::Bytes(bs)) = bad_commit.get_mut("commitment") {
        bs[0] ^= 0x01;
    }
    assert!(
        !sigma_verify_ipa(&Value::Map(bad_commit), None).unwrap(),
        "tampered IPA commitment must be rejected"
    );

    // Tamper L[0] byte
    let mut bad_l = orig_map.clone();
    if let Some(Value::List(ls)) = bad_l.get_mut("L") {
        if let Value::Bytes(bs) = &mut ls[0] {
            bs[5] ^= 0x80;
        }
    }
    assert!(
        !sigma_verify_ipa(&Value::Map(bad_l), None).unwrap(),
        "tampered IPA L[0] must be rejected"
    );

    // Tamper R[1] byte
    let mut bad_r = orig_map.clone();
    if let Some(Value::List(rs)) = bad_r.get_mut("R") {
        if let Value::Bytes(bs) = &mut rs[1] {
            bs[10] ^= 0x04;
        }
    }
    assert!(
        !sigma_verify_ipa(&Value::Map(bad_r), None).unwrap(),
        "tampered IPA R[1] must be rejected"
    );

    // Tamper a_final
    let mut bad_a = orig_map.clone();
    bad_a.insert("a_final".to_string(), Value::Int(999_999));
    assert!(
        !sigma_verify_ipa(&Value::Map(bad_a), None).unwrap(),
        "tampered IPA a_final must be rejected"
    );

    // Tamper b_final
    let mut bad_b = orig_map.clone();
    bad_b.insert("b_final".to_string(), Value::Int(123_456));
    assert!(
        !sigma_verify_ipa(&Value::Map(bad_b), None).unwrap(),
        "tampered IPA b_final must be rejected"
    );
}

#[test]
fn tier_b_aes_sbox_and_arx_sweep_cpu_and_wgpu_bit_exact_parity() {
    const N: usize = 4096;

    // 4,096 deterministic bytes covering all 256 byte values 16 times
    let sbox_inputs: Vec<u8> = (0..N).map(|i| ((i * 73 + 19) & 0xFF) as u8).collect();
    let expected_sbox = simd_bitslice_aes_sbox_batch(&sbox_inputs);

    // Spot-check NIST FIPS 197 S-box fixed vectors: S(0x00)=0x63, S(0x01)=0x7c, S(0x53)=0xed, S(0xff)=0x16
    let fips_in = [0x00u8, 0x01, 0x53, 0xff];
    let fips_expected = [0x63u8, 0x7c, 0xed, 0x16];
    assert_eq!(
        batch_aes_sbox_sweep(&fips_in, KernelConfig::cpu()).value,
        fips_expected
    );

    let cpu_sbox = batch_aes_sbox_sweep(&sbox_inputs, KernelConfig::cpu());
    assert_eq!(cpu_sbox.backend, ExecutionBackend::CpuSimd);
    assert!(cpu_sbox.warning.is_none());
    assert_eq!(cpu_sbox.value, expected_sbox);

    let gpu_sbox = batch_aes_sbox_sweep(&sbox_inputs, KernelConfig::gpu());
    assert_eq!(gpu_sbox.value, expected_sbox);
    match gpu_sbox.backend {
        ExecutionBackend::WgpuGpu => assert!(gpu_sbox.warning.is_none()),
        ExecutionBackend::CpuSimd => {
            assert_eq!(gpu_sbox.warning.as_deref(), Some(GPU_FALLBACK_WARNING));
        }
        other => panic!("unexpected backend for batch_aes_sbox_sweep: {other:?}"),
    }

    // 4,096 deterministic ChaCha20 4-word states (including RFC 8439 §2.1.1 test vector at index 0)
    let mut arx_states: Vec<[u32; 4]> = Vec::with_capacity(N);
    arx_states.push([0x1111_1111, 0x0102_0304, 0x9b8d_6f43, 0x0123_4567]);
    for i in 1..N {
        let x = i as u32;
        arx_states.push([
            x.wrapping_mul(0x9e37_79b9),
            x.wrapping_mul(0x85eb_ca6b) ^ 0x1234_5678,
            x.wrapping_mul(0xc2b2_ae35) ^ 0xdead_beef,
            x.wrapping_mul(0x27d4_eb2f) ^ 0xcafe_babe,
        ]);
    }
    let expected_arx: Vec<[u32; 4]> = arx_states.iter().copied().map(scalar_chacha_qr).collect();
    // Verify RFC 8439 §2.1.1 quarter-round test vector at index 0
    assert_eq!(
        expected_arx[0],
        [0xea2a_92f4, 0xcb1c_f8ce, 0x4581_472e, 0x5881_c4bb]
    );

    assert_eq!(simd_arx_chacha_qr_sweep(&arx_states), expected_arx);

    let cpu_arx = batch_arx_qr_sweep(&arx_states, KernelConfig::cpu());
    assert_eq!(cpu_arx.backend, ExecutionBackend::CpuSimd);
    assert!(cpu_arx.warning.is_none());
    assert_eq!(cpu_arx.value, expected_arx);

    let gpu_arx = batch_arx_qr_sweep(&arx_states, KernelConfig::gpu());
    assert_eq!(gpu_arx.value, expected_arx);
    match gpu_arx.backend {
        ExecutionBackend::WgpuGpu => assert!(gpu_arx.warning.is_none()),
        ExecutionBackend::CpuSimd => {
            assert_eq!(gpu_arx.warning.as_deref(), Some(GPU_FALLBACK_WARNING));
        }
        other => panic!("unexpected backend for batch_arx_qr_sweep: {other:?}"),
    }

    // When `feature = "gpu-wgpu"` is enabled: validate both WGSL shaders via `naga` -> SPIR-V
    // and dispatch live on `WgpuDeviceContext` if an adapter is present.
    #[cfg(feature = "gpu-wgpu")]
    {
        use proofoven_eval::gpu_kernels::{
            validate_wgsl_shader, WgpuDeviceContext, AES_SBOX_SWEEP_WGSL,
            ARX_CHACHA_QR_SWEEP_WGSL,
        };

        let sbox_spv =
            validate_wgsl_shader(AES_SBOX_SWEEP_WGSL).expect("AES_SBOX_SWEEP_WGSL must validate");
        assert!(!sbox_spv.is_empty());

        let arx_spv = validate_wgsl_shader(ARX_CHACHA_QR_SWEEP_WGSL)
            .expect("ARX_CHACHA_QR_SWEEP_WGSL must validate");
        assert!(!arx_spv.is_empty());

        if let Ok(ctx) = WgpuDeviceContext::try_init() {
            let live_sbox = ctx
                .dispatch_aes_sbox_sweep(&sbox_inputs)
                .expect("live wgpu AES S-box sweep");
            assert_eq!(live_sbox, expected_sbox);

            let live_arx = ctx
                .dispatch_arx_qr_sweep(&arx_states)
                .expect("live wgpu ARX ChaCha QR sweep");
            assert_eq!(live_arx, expected_arx);
        }
    }
}

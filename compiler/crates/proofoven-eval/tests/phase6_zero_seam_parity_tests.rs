#![forbid(unsafe_code)]

//! Phase 6.3 — Zero-Seam Cross-Backend Differential Parity Suite.
//!
//! Asserts bit-exact agreement across thousands of deterministic, edge-case, and
//! seeded-randomized inputs between:
//! 1. **AST Tree-Walker (`eval.rs`) == Bytecode VM (`vm.rs`)** across every core
//!    cryptographic primitive:
//!    `P256`, `Ristretto255`, `BLS12_381`, `MLKEM`, `AES128`, `AES_GCM`, `ChaCha20`,
//!    `ChaCha20_Poly1305`, `SPECK`, `Ascon`, `RSA_OAEP`, `RSA_PSS`, `SHA256`,
//!    `SHA3_256`, `BLAKE3`, `HMAC_SHA256`, `Poseidon2`, `Shamir`, `Rabin`, `Paillier`,
//!    `GoldwasserMicali`, `ntt`/`intt`.
//! 2. **CPU Scalar Reference vs. `pulp` SIMD & GPU-Fallback Kernels**:
//!    `ntt`/`intt`, `merkle_root`, `batch_ec_mul`, bitsliced AES S-box, plus
//!    SIMD XOR, mod-3329 add/sub, and ARX ChaCha quarter-round sweeps.

use num_bigint::BigInt;
use proofoven_eval::gpu_kernels::{
    batch_add_mod3329, batch_aes_sbox_sweep, batch_arx_qr_sweep, batch_ec_mul_p256,
    batch_ec_mul_p256_with_device, batch_ec_mul_ristretto, batch_ec_mul_ristretto_with_device,
    batch_xor, intt_3329, intt_3329_with_device, intt_mod3329, merkle_root_blake3,
    merkle_root_blake3_with_device, mod_pow_3329, ntt_3329, ntt_3329_with_device, ntt_mod3329,
    simd_arx_chacha_qr_sweep, simd_batch_add_mod3329, simd_batch_sub_mod3329,
    simd_bitslice_aes_sbox_batch, simd_xor_bytes, zeta_256, KernelConfig, NTT_Q,
};
use proofoven_eval::stdlib::crypto::{
    curve_generator, ec_scalar_mul, p256_order, ristretto_order,
};
use proofoven_eval::stdlib::{parse_raw_bigint, values_equal};
use proofoven_eval::{EvalOptions, EvalSession, Value};
use proofoven_syntax::{parse, SourceFile};

/// Deterministic SplitMix64 PRNG for reproducible randomized differential fuzzing.
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let w = self.next_u64().to_le_bytes();
            let take = (len - out.len()).min(8);
            out.extend_from_slice(&w[..take]);
        }
        out
    }

    fn next_bytes_mod(&mut self, max_len: u64) -> Vec<u8> {
        let len = (self.next_u64() % max_len) as usize;
        self.next_bytes(len)
    }

    fn next_bigint_256(&mut self) -> BigInt {
        let bs = self.next_bytes(32);
        BigInt::from_bytes_be(num_bigint::Sign::Plus, &bs)
    }
}

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

/// Dual-backend harness that loads a `.oven` source containing user `fn` definitions
/// into both a Bytecode VM session (`use_vm = true`) and an AST Tree-Walker session
/// (`use_vm = false`), asserts that every declared function genuinely compiled to VM
/// bytecode, and verifies bit-exact parity of return values, errors, prints, logs,
/// warnings, and traces on every call.
struct DualBackendHarness {
    vm: EvalSession,
    ast: EvalSession,
    checks_run: usize,
}

impl DualBackendHarness {
    fn new(src: &str, seed: u64) -> Self {
        let ast_file = parse_ok(src);
        let mut opts = EvalOptions::default();
        opts.seed = seed;
        opts.max_steps = 5_000_000;

        let mut vm = EvalSession::new(opts.clone()).with_vm(true);
        vm.load_file(&ast_file)
            .unwrap_or_else(|e| panic!("VM load_file failed: {e}"));
        vm.ensure_vm_compiled();

        assert!(
            !vm.vm_fn_ids.is_empty(),
            "DualBackendHarness requires at least one `fn` so bytecode VM actually executes"
        );
        for (fname, &fn_id) in &vm.vm_fn_ids {
            assert!(
                vm.vm_chunks.get(fn_id).and_then(|c| c.as_ref()).is_some(),
                "function `{fname}` failed to compile to VM bytecode!"
            );
        }

        let mut ast = EvalSession::new(opts).with_vm(false);
        ast.load_file(&ast_file)
            .unwrap_or_else(|e| panic!("AST load_file failed: {e}"));

        Self {
            vm,
            ast,
            checks_run: 0,
        }
    }

    fn call_and_assert_parity(
        &mut self,
        label: &str,
        fn_name: &str,
        args: Vec<Value>,
        trial_seed: u64,
    ) -> Result<Value, String> {
        self.vm.reset_for_trial(trial_seed);
        self.ast.reset_for_trial(trial_seed);

        let vm_res = self.vm.call_fn(fn_name, args.clone());
        let ast_res = self.ast.call_fn(fn_name, args);

        assert_eq!(
            vm_res, ast_res,
            "[{label}] VM vs AST result mismatch for `{fn_name}`"
        );
        assert_eq!(
            self.vm.prints, self.ast.prints,
            "[{label}] VM vs AST prints mismatch"
        );
        assert_eq!(
            self.vm.logs, self.ast.logs,
            "[{label}] VM vs AST logs mismatch"
        );
        assert_eq!(
            self.vm.warnings, self.ast.warnings,
            "[{label}] VM vs AST warnings mismatch"
        );
        assert_eq!(
            self.vm.trace, self.ast.trace,
            "[{label}] VM vs AST trace mismatch"
        );

        self.checks_run += 1;
        vm_res
    }
}

fn bigint_to_val(b: &BigInt) -> Value {
    Value::BigInt(b.clone())
}

// ============================================================================
// 1. AST == VM: Elliptic Curves (P256, Ristretto255, BLS12_381)
// ============================================================================

#[test]
fn parity_ast_vm_ec_curves_p256_ristretto255_bls12_381() {
    let src = r#"
fn p256_ops(s1: Int, s2: Int) -> (Bool, Bool, Bool, Bool):
  let p1 = P256.G * s1
  let p2 = P256.G * s2
  let sum1 = p1 + p2
  let sum2 = P256.G * (s1 + s2)
  let on1 = P256.is_on_curve(p1)
  let on2 = P256.is_on_curve(sum1)
  let neg_ok = (p1 + (-p1)) == P256.O
  return (sum1 == sum2, on1, on2, neg_ok)

fn ristretto_ops(s1: Int, s2: Int) -> (Bool, Bool, Bool, Bool):
  let p1 = Ristretto255.G * s1
  let p2 = Ristretto255.G * s2
  let sum1 = p1 + p2
  let sum2 = Ristretto255.G * (s1 + s2)
  let on1 = Ristretto255.is_on_curve(p1)
  let on2 = Ristretto255.is_on_curve(sum1)
  let neg_ok = (p1 + (-p1)) == Ristretto255.O
  return (sum1 == sum2, on1, on2, neg_ok)

fn bls_ops(a: Int, b: Int, msg: Bytes) -> (Bool, Bool, Bool, Bool):
  let g1 = BLS12_381.g1()
  let g2 = BLS12_381.g2()
  let p = BLS12_381.scalar_mul_g1(g1, a)
  let q = BLS12_381.scalar_mul_g2(g2, b)
  let bil = BLS12_381.pairing_check(p, q, BLS12_381.scalar_mul_g1(g1, a * b), g2)
  let pk = BLS12_381.scalar_mul_g2(g2, a)
  let sig = BLS12_381.sign(a, msg)
  let ok = BLS12_381.verify(pk, msg, sig)
  let bad_msg = BLS12_381.verify(pk, msg || Hex("ff"), sig)
  let bad_sig = BLS12_381.verify(pk, msg, Hex("deadbeef"))
  return (bil, ok, bad_msg, bad_sig)
"#;

    let mut h = DualBackendHarness::new(src, 0x6301_0001);
    let mut rng = SplitMix64::new(0x6301_AAAA);

    let p256_n = p256_order();
    let ris_l = ristretto_order();
    let bls_r =
        parse_raw_bigint("0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001")
            .unwrap();
    let high_255: BigInt = (BigInt::from(1u8) << 255usize) - BigInt::from(1u8);
    let high_256: BigInt = (BigInt::from(1u8) << 256usize) - BigInt::from(1u8);

    // Edge scalars for P256 & Ristretto255: 0, 1, 2, order-1, order, order+1, -1, high-bit scalars
    let p256_edges = vec![
        BigInt::from(0),
        BigInt::from(1),
        BigInt::from(2),
        BigInt::from(-1),
        &p256_n - BigInt::from(1),
        p256_n.clone(),
        &p256_n + BigInt::from(1),
        high_255.clone(),
        high_256.clone(),
    ];
    for (i, s1) in p256_edges.iter().enumerate() {
        let s2 = &p256_edges[(i + 3) % p256_edges.len()];
        let val = h
            .call_and_assert_parity(
                &format!("p256_edge_{i}"),
                "p256_ops",
                vec![bigint_to_val(s1), bigint_to_val(s2)],
                i as u64,
            )
            .expect("p256_ops edge must succeed");
        assert_eq!(
            val,
            Value::Tuple(vec![
                Value::Bool(true),
                Value::Bool(true),
                Value::Bool(true),
                Value::Bool(true),
            ])
        );
    }

    let ris_edges = vec![
        BigInt::from(0),
        BigInt::from(1),
        BigInt::from(2),
        BigInt::from(-1),
        &ris_l - BigInt::from(1),
        ris_l.clone(),
        &ris_l + BigInt::from(1),
        high_255.clone(),
        high_256.clone(),
    ];
    for (i, s1) in ris_edges.iter().enumerate() {
        let s2 = &ris_edges[(i + 4) % ris_edges.len()];
        let val = h
            .call_and_assert_parity(
                &format!("ristretto_edge_{i}"),
                "ristretto_ops",
                vec![bigint_to_val(s1), bigint_to_val(s2)],
                100 + i as u64,
            )
            .expect("ristretto_ops edge must succeed");
        assert_eq!(
            val,
            Value::Tuple(vec![
                Value::Bool(true),
                Value::Bool(true),
                Value::Bool(true),
                Value::Bool(true),
            ])
        );
    }

    // 150 randomized P256 + 150 randomized Ristretto255 pairs
    for i in 0..150usize {
        let s1 = rng.next_bigint_256();
        let s2 = rng.next_bigint_256();
        let v1 = h
            .call_and_assert_parity(
                &format!("p256_rand_{i}"),
                "p256_ops",
                vec![bigint_to_val(&s1), bigint_to_val(&s2)],
                1000 + i as u64,
            )
            .unwrap();
        assert_eq!(
            v1,
            Value::Tuple(vec![Value::Bool(true); 4])
        );

        let v2 = h
            .call_and_assert_parity(
                &format!("ris_rand_{i}"),
                "ristretto_ops",
                vec![bigint_to_val(&s1), bigint_to_val(&s2)],
                2000 + i as u64,
            )
            .unwrap();
        assert_eq!(
            v2,
            Value::Tuple(vec![Value::Bool(true); 4])
        );
    }

    // BLS12-381 edge + randomized scalars (including 0, 1, r-1, r, r+1, empty msg)
    let bls_edges = vec![
        (BigInt::from(0), BigInt::from(1), vec![]),
        (BigInt::from(1), BigInt::from(1), b"a".to_vec()),
        (&bls_r - BigInt::from(1), BigInt::from(7), b"edge-r-1".to_vec()),
        (bls_r.clone(), BigInt::from(3), b"edge-r".to_vec()),
        (&bls_r + BigInt::from(1), &bls_r - BigInt::from(2), vec![0xFF; 64]),
    ];
    for (i, (a, b, msg)) in bls_edges.into_iter().enumerate() {
        let _ = h
            .call_and_assert_parity(
                &format!("bls_edge_{i}"),
                "bls_ops",
                vec![bigint_to_val(&a), bigint_to_val(&b), Value::Bytes(msg)],
                3000 + i as u64,
            )
            .unwrap();
    }
    for i in 0..25usize {
        let a = rng.next_bigint_256();
        let b = rng.next_bigint_256();
        let msg = rng.next_bytes(i * 3);
        let _ = h
            .call_and_assert_parity(
                &format!("bls_rand_{i}"),
                "bls_ops",
                vec![bigint_to_val(&a), bigint_to_val(&b), Value::Bytes(msg)],
                4000 + i as u64,
            )
            .unwrap();
    }

    assert!(h.checks_run >= 340);
}

// ============================================================================
// 2. AST == VM: ML-KEM (512 / 768 / 1024 + Implicit Rejection + Malformed)
// ============================================================================

#[test]
fn parity_ast_vm_mlkem_512_768_1024() {
    let src = r#"
fn mlkem_roundtrip(level: Int) -> (Bytes, Bytes, Bytes, Bool):
  let (pk, sk) = MLKEM.keygen(level)
  let (ct, ss1) = MLKEM.encaps(pk)
  let ss2 = MLKEM.decaps(sk, ct)
  return (ct, ss1, ss2, ss1 == ss2)

fn mlkem_decaps_raw(sk: Bytes, ct: Bytes) -> Bytes:
  return MLKEM.decaps(sk, ct)

fn mlkem_encaps_raw(pk: Bytes) -> (Bytes, Bytes):
  return MLKEM.encaps(pk)
"#;

    let mut h = DualBackendHarness::new(src, 0x6302_0001);
    let mut rng = SplitMix64::new(0x6302_BBBB);

    for &level in &[512i128, 768, 1024] {
        for trial in 0..10u64 {
            let seed = 0x1000 + (level as u64) * 100 + trial;
            let res = h
                .call_and_assert_parity(
                    &format!("mlkem_{level}_trial_{trial}"),
                    "mlkem_roundtrip",
                    vec![Value::Int(level)],
                    seed,
                )
                .unwrap();
            let Value::Tuple(items) = res else {
                panic!("expected tuple");
            };
            assert_eq!(items[3], Value::Bool(true));
        }
    }

    // Tampered ciphertext (implicit rejection) & malformed lengths across AST vs VM
    let (pk, sk) = proofoven_eval::stdlib::crypto::mlkem_keygen_deterministic(
        768,
        &[0x11; 32],
        &[0x22; 32],
    )
    .unwrap();
    let (ct, ss_good) =
        proofoven_eval::stdlib::crypto::mlkem_encaps_deterministic(&pk, &[0x33; 32]).unwrap();

    for flip_pos in [0usize, 1, 31, 32, ct.len() / 2, ct.len() - 1] {
        let mut bad_ct = ct.clone();
        bad_ct[flip_pos] ^= 0x81;
        let ss_rej = h
            .call_and_assert_parity(
                &format!("mlkem_implicit_reject_{flip_pos}"),
                "mlkem_decaps_raw",
                vec![Value::Bytes(sk.clone()), Value::Bytes(bad_ct)],
                5000 + flip_pos as u64,
            )
            .unwrap();
        assert_ne!(ss_rej, Value::Bytes(ss_good.clone()));
    }

    // Malformed / truncated / oversized sk, ct, pk (must produce identical Err in VM and AST)
    for bad_len in [0usize, 1, 31, 32, 100, ct.len() - 1, ct.len() + 1] {
        let junk = rng.next_bytes(bad_len);
        let res = h.call_and_assert_parity(
            &format!("mlkem_bad_ct_len_{bad_len}"),
            "mlkem_decaps_raw",
            vec![Value::Bytes(sk.clone()), Value::Bytes(junk.clone())],
            6000 + bad_len as u64,
        );
        assert!(res.is_err());

        let res2 = h.call_and_assert_parity(
            &format!("mlkem_bad_pk_len_{bad_len}"),
            "mlkem_encaps_raw",
            vec![Value::Bytes(junk)],
            7000 + bad_len as u64,
        );
        assert!(res2.is_err());
    }

    assert!(h.checks_run >= 50);
}

// ============================================================================
// 3. AST == VM: AES128, AES_GCM, ChaCha20, ChaCha20_Poly1305
// ============================================================================

#[test]
fn parity_ast_vm_symmetric_aes128_aes_gcm_chacha20_poly1305() {
    let src = r#"
fn aes128_rt(pt: Bytes, key: Bytes) -> (Bytes, Bytes, Bool):
  let ct = AES128.encrypt(pt = pt, key = key)
  let dec = AES128.decrypt(ct = ct, key = key)
  return (ct, dec, dec == pt)

fn aes_gcm_rt(key: Bytes, nonce: Bytes, aad: Bytes, pt: Bytes) -> (Bytes, Bytes, Bytes, Bool):
  let (ct, tag) = AES_GCM.encrypt(key, nonce, aad, pt)
  let dec = AES_GCM.decrypt(key, nonce, aad, ct, tag)
  return (ct, tag, dec, dec == pt)

fn aes_gcm_dec_raw(key: Bytes, nonce: Bytes, aad: Bytes, ct: Bytes, tag: Bytes) -> Bytes:
  return AES_GCM.decrypt(key, nonce, aad, ct, tag)

fn chacha_rt(key: Bytes, nonce: Bytes, ctr: Int, data: Bytes) -> (Bytes, Bytes, Bool):
  let ct = ChaCha20.encrypt(key, nonce, ctr, data)
  let dec = ChaCha20.decrypt(key, nonce, ctr, ct)
  return (ct, dec, dec == data)

fn chacha_aead_rt(key: Bytes, nonce: Bytes, aad: Bytes, pt: Bytes) -> (Bytes, Bytes, Bytes, Bool):
  let (ct, tag) = ChaCha20_Poly1305.encrypt(key, nonce, aad, pt)
  let dec = ChaCha20_Poly1305.decrypt(key, nonce, aad, ct, tag)
  return (ct, tag, dec, dec == pt)

fn chacha_aead_dec_raw(key: Bytes, nonce: Bytes, aad: Bytes, ct: Bytes, tag: Bytes) -> Bytes:
  return ChaCha20_Poly1305.decrypt(key, nonce, aad, ct, tag)
"#;

    let mut h = DualBackendHarness::new(src, 0x6303_0001);
    let mut rng = SplitMix64::new(0x6303_CCCC);

    // AES-128: edge + 150 randomized + malformed
    let aes_edges = [
        (vec![0u8; 16], vec![0u8; 16]),
        (vec![0xFFu8; 16], vec![0xFFu8; 16]),
        (
            vec![
                0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc,
                0xdd, 0xee, 0xff,
            ],
            vec![
                0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c,
                0x0d, 0x0e, 0x0f,
            ],
        ),
    ];
    for (i, (pt, key)) in aes_edges.iter().enumerate() {
        let v = h
            .call_and_assert_parity(
                &format!("aes128_edge_{i}"),
                "aes128_rt",
                vec![Value::Bytes(pt.clone()), Value::Bytes(key.clone())],
                i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    for i in 0..150usize {
        let pt = rng.next_bytes(16);
        let key = rng.next_bytes(16);
        let v = h
            .call_and_assert_parity(
                &format!("aes128_rand_{i}"),
                "aes128_rt",
                vec![Value::Bytes(pt), Value::Bytes(key)],
                100 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    for bad_len in [0usize, 1, 15, 17, 32] {
        let res = h.call_and_assert_parity(
            &format!("aes128_bad_len_{bad_len}"),
            "aes128_rt",
            vec![Value::Bytes(vec![0u8; bad_len]), Value::Bytes(vec![0u8; 16])],
            500 + bad_len as u64,
        );
        assert!(res.is_err());
    }

    // AES-GCM: edge lengths (0, 1, 15, 16, 17, 31, 32, 64, 512), non-12-byte nonces, wrong tags, + 150 rand
    let gcm_lens = [0usize, 1, 15, 16, 17, 31, 32, 63, 64, 257, 512];
    for (idx, &pt_len) in gcm_lens.iter().enumerate() {
        let key = rng.next_bytes(16);
        let nonce_len = if idx % 3 == 0 { 16 } else { 12 };
        let nonce = rng.next_bytes(nonce_len);
        let aad = rng.next_bytes(gcm_lens[(idx + 4) % gcm_lens.len()].min(64));
        let pt = rng.next_bytes(pt_len);
        let v = h
            .call_and_assert_parity(
                &format!("aes_gcm_len_{pt_len}"),
                "aes_gcm_rt",
                vec![
                    Value::Bytes(key.clone()),
                    Value::Bytes(nonce.clone()),
                    Value::Bytes(aad.clone()),
                    Value::Bytes(pt),
                ],
                1000 + idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[3], Value::Bool(true));
        let ct = t[0].as_bytes().unwrap();
        let mut bad_tag = t[1].as_bytes().unwrap();
        bad_tag[idx % 16] ^= 0x01;
        let err = h.call_and_assert_parity(
            &format!("aes_gcm_bad_tag_{idx}"),
            "aes_gcm_dec_raw",
            vec![
                Value::Bytes(key),
                Value::Bytes(nonce),
                Value::Bytes(aad),
                Value::Bytes(ct),
                Value::Bytes(bad_tag),
            ],
            2000 + idx as u64,
        );
        assert!(err.is_err());
    }
    // Empty nonce & truncated tag error parity
    assert!(h
        .call_and_assert_parity(
            "aes_gcm_empty_nonce",
            "aes_gcm_rt",
            vec![
                Value::Bytes(vec![0u8; 16]),
                Value::Bytes(vec![]),
                Value::Bytes(vec![]),
                Value::Bytes(vec![1, 2, 3]),
            ],
            2500,
        )
        .is_err());
    assert!(h
        .call_and_assert_parity(
            "aes_gcm_trunc_tag",
            "aes_gcm_dec_raw",
            vec![
                Value::Bytes(vec![0u8; 16]),
                Value::Bytes(vec![1u8; 12]),
                Value::Bytes(vec![]),
                Value::Bytes(vec![1, 2, 3]),
                Value::Bytes(vec![0u8; 15]),
            ],
            2501,
        )
        .is_err());

    for i in 0..150usize {
        let key = rng.next_bytes(16);
        let nonce = rng.next_bytes(12);
        let aad = rng.next_bytes_mod(48);
        let pt = rng.next_bytes_mod(96);
        let v = h
            .call_and_assert_parity(
                &format!("aes_gcm_rand_{i}"),
                "aes_gcm_rt",
                vec![
                    Value::Bytes(key),
                    Value::Bytes(nonce),
                    Value::Bytes(aad),
                    Value::Bytes(pt),
                ],
                3000 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[3], Value::Bool(true));
    }

    // ChaCha20 & ChaCha20-Poly1305: edge counters, lengths, wrong tags, + 150 rand each
    for (idx, &ctr) in [0i128, 1, 0xFFFF_FFFE, 0xFFFF_FFFF].iter().enumerate() {
        let key = rng.next_bytes(32);
        let nonce = rng.next_bytes(12);
        let data = rng.next_bytes(idx * 65);
        let v = h
            .call_and_assert_parity(
                &format!("chacha_ctr_{idx}"),
                "chacha_rt",
                vec![
                    Value::Bytes(key),
                    Value::Bytes(nonce),
                    Value::Int(ctr),
                    Value::Bytes(data),
                ],
                4000 + idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    assert!(h
        .call_and_assert_parity(
            "chacha_neg_ctr",
            "chacha_rt",
            vec![
                Value::Bytes(vec![0u8; 32]),
                Value::Bytes(vec![0u8; 12]),
                Value::Int(-1),
                Value::Bytes(vec![1, 2]),
            ],
            4099,
        )
        .is_err());

    for i in 0..150usize {
        let key = rng.next_bytes(32);
        let nonce = rng.next_bytes(12);
        let ctr = (rng.next_u64() as u32) as i128;
        let data = rng.next_bytes_mod(140);
        let v = h
            .call_and_assert_parity(
                &format!("chacha_rand_{i}"),
                "chacha_rt",
                vec![
                    Value::Bytes(key.clone()),
                    Value::Bytes(nonce.clone()),
                    Value::Int(ctr),
                    Value::Bytes(data.clone()),
                ],
                5000 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));

        let aad = rng.next_bytes_mod(40);
        let va = h
            .call_and_assert_parity(
                &format!("chacha_aead_rand_{i}"),
                "chacha_aead_rt",
                vec![
                    Value::Bytes(key.clone()),
                    Value::Bytes(nonce.clone()),
                    Value::Bytes(aad.clone()),
                    Value::Bytes(data),
                ],
                6000 + i as u64,
            )
            .unwrap();
        let Value::Tuple(ta) = va else { panic!() };
        assert_eq!(ta[3], Value::Bool(true));

        if i < 20 {
            let ct = ta[0].as_bytes().unwrap();
            let mut bad_tag = ta[1].as_bytes().unwrap();
            bad_tag[i % 16] ^= 0x80;
            let err = h.call_and_assert_parity(
                &format!("chacha_aead_bad_tag_{i}"),
                "chacha_aead_dec_raw",
                vec![
                    Value::Bytes(key),
                    Value::Bytes(nonce),
                    Value::Bytes(aad),
                    Value::Bytes(ct),
                    Value::Bytes(bad_tag),
                ],
                7000 + i as u64,
            );
            assert!(err.is_err());
        }
    }

    assert!(h.checks_run >= 640);
}

// ============================================================================
// 4. AST == VM: SPECK (32/64, 64/128, 128/128) & Ascon (AEAD128, Hash256)
// ============================================================================

#[test]
fn parity_ast_vm_speck_and_ascon() {
    let src = r#"
fn speck_auto_rt(key: Bytes, pt: Bytes) -> (Bytes, Bytes, Bool):
  let ct = SPECK.encrypt(key = key, pt = pt)
  let dec = SPECK.decrypt(key = key, ct = ct)
  return (ct, dec, dec == pt)

fn speck_round_op(x: Int, y: Int, k: Int) -> (Int, Int):
  return SPECK.encrypt_round(x, y, k)

fn ascon_rt(key: Bytes, nonce: Bytes, aad: Bytes, pt: Bytes) -> (Bytes, Bytes, Bytes, Bool):
  let (ct, tag) = Ascon.encrypt(key, nonce, aad, pt)
  let dec = Ascon.decrypt(key, nonce, aad, ct, tag)
  return (ct, tag, dec, dec == pt)

fn ascon_open_raw(key: Bytes, nonce: Bytes, aad: Bytes, ct: Bytes, tag: Bytes) -> Any:
  return Ascon.open(key, nonce, aad, ct, tag)

fn ascon_hash_op(msg: Bytes) -> Bytes:
  return Ascon.hash(msg)
"#;

    let mut h = DualBackendHarness::new(src, 0x6304_0001);
    let mut rng = SplitMix64::new(0x6304_DDDD);

    // SPECK across all 3 variants (8/4, 16/8, 16/16) — edge all-0/all-FF + 100 rand each
    for &(klen, blen) in &[(8usize, 4usize), (16, 8), (16, 16)] {
        for fill in [0x00u8, 0xFFu8] {
            let v = h
                .call_and_assert_parity(
                    &format!("speck_{klen}_{blen}_fill_{fill:02x}"),
                    "speck_auto_rt",
                    vec![Value::Bytes(vec![fill; klen]), Value::Bytes(vec![fill; blen])],
                    (klen * 100 + blen * 10 + fill as usize) as u64,
                )
                .unwrap();
            let Value::Tuple(t) = v else { panic!() };
            assert_eq!(t[2], Value::Bool(true));
        }
        for i in 0..100usize {
            let k = rng.next_bytes(klen);
            let p = rng.next_bytes(blen);
            let v = h
                .call_and_assert_parity(
                    &format!("speck_{klen}_{blen}_rand_{i}"),
                    "speck_auto_rt",
                    vec![Value::Bytes(k), Value::Bytes(p)],
                    1000 + (klen * 1000 + blen * 100 + i) as u64,
                )
                .unwrap();
            let Value::Tuple(t) = v else { panic!() };
            assert_eq!(t[2], Value::Bool(true));
        }
    }
    // SPECK malformed lengths + round function
    for &(kl, bl) in &[(0usize, 0usize), (8, 8), (16, 4), (32, 16)] {
        assert!(h
            .call_and_assert_parity(
                &format!("speck_bad_{kl}_{bl}"),
                "speck_auto_rt",
                vec![Value::Bytes(vec![0u8; kl]), Value::Bytes(vec![0u8; bl])],
                5000 + (kl * 10 + bl) as u64,
            )
            .is_err());
    }
    for i in 0..50usize {
        let x = (rng.next_u64() as u32) as i128;
        let y = (rng.next_u64() as u32) as i128;
        let k = (rng.next_u64() as u32) as i128;
        let _ = h
            .call_and_assert_parity(
                &format!("speck_round_{i}"),
                "speck_round_op",
                vec![Value::Int(x), Value::Int(y), Value::Int(k)],
                6000 + i as u64,
            )
            .unwrap();
    }

    // Ascon AEAD + Hash across boundary lengths (0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 64, 256) + 200 rand
    for (idx, &len) in [0usize, 1, 7, 8, 9, 15, 16, 17, 31, 32, 64, 256].iter().enumerate() {
        let key = rng.next_bytes(16);
        let nonce = rng.next_bytes(16);
        let aad = rng.next_bytes(len % 33);
        let pt = rng.next_bytes(len);
        let v = h
            .call_and_assert_parity(
                &format!("ascon_edge_{len}"),
                "ascon_rt",
                vec![
                    Value::Bytes(key.clone()),
                    Value::Bytes(nonce.clone()),
                    Value::Bytes(aad.clone()),
                    Value::Bytes(pt.clone()),
                ],
                7000 + idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[3], Value::Bool(true));

        let ct = t[0].as_bytes().unwrap();
        let mut bad_tag = t[1].as_bytes().unwrap();
        bad_tag[idx % 16] ^= 0x01;
        let rej = h
            .call_and_assert_parity(
                &format!("ascon_bad_tag_{len}"),
                "ascon_open_raw",
                vec![
                    Value::Bytes(key.clone()),
                    Value::Bytes(nonce.clone()),
                    Value::Bytes(aad.clone()),
                    Value::Bytes(ct.clone()),
                    Value::Bytes(bad_tag),
                ],
                7500 + idx as u64,
            )
            .unwrap();
        assert_eq!(rej, Value::Unit);

        // Truncated tag returns None (Unit) cleanly in both VM and AST
        let rej_trunc = h
            .call_and_assert_parity(
                &format!("ascon_trunc_tag_{len}"),
                "ascon_open_raw",
                vec![
                    Value::Bytes(key),
                    Value::Bytes(nonce),
                    Value::Bytes(aad),
                    Value::Bytes(ct),
                    Value::Bytes(vec![0u8; 8]),
                ],
                7600 + idx as u64,
            )
            .unwrap();
        assert_eq!(rej_trunc, Value::Unit);

        let _ = h
            .call_and_assert_parity(
                &format!("ascon_hash_edge_{len}"),
                "ascon_hash_op",
                vec![Value::Bytes(pt)],
                7800 + idx as u64,
            )
            .unwrap();
    }

    for i in 0..200usize {
        let key = rng.next_bytes(16);
        let nonce = rng.next_bytes(16);
        let aad = rng.next_bytes_mod(40);
        let pt = rng.next_bytes_mod(80);
        let v = h
            .call_and_assert_parity(
                &format!("ascon_rand_{i}"),
                "ascon_rt",
                vec![
                    Value::Bytes(key),
                    Value::Bytes(nonce),
                    Value::Bytes(aad),
                    Value::Bytes(pt.clone()),
                ],
                8000 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[3], Value::Bool(true));

        let _ = h
            .call_and_assert_parity(
                &format!("ascon_hash_rand_{i}"),
                "ascon_hash_op",
                vec![Value::Bytes(pt)],
                9000 + i as u64,
            )
            .unwrap();
    }

    assert!(h.checks_run >= 800);
}

// ============================================================================
// 5. AST == VM: RSA_OAEP & RSA_PSS (Valid + Wrong Label/Padding/Salt/Malformed)
// ============================================================================

#[test]
fn parity_ast_vm_rsa_oaep_and_rsa_pss() {
    let src = r#"
fn oaep_keygen_2048() -> (Any, Any):
  // STD-13: RSA minimum/default modulus size is 2048 bits
  return RSA_OAEP.keygen(2048)

fn oaep_rt(pk: Any, sk: Any, msg: Bytes, label: Bytes) -> (Bytes, Any, Bool):
  let ct = RSA_OAEP.encrypt(pk, msg, label)
  let dec = RSA_OAEP.decrypt(sk, ct, label)
  return (ct, dec, dec == msg)

fn oaep_dec_raw(sk: Any, ct: Bytes, label: Bytes) -> Any:
  return RSA_OAEP.decrypt(sk, ct, label)

fn pss_rt(pk: Any, sk: Any, msg: Bytes, salt_len: Int) -> (Bytes, Bool, Bool):
  let sig = RSA_PSS.sign(sk, msg, salt_len)
  let ok = RSA_PSS.verify(pk, msg, sig, salt_len)
  let bad = RSA_PSS.verify(pk, msg || Hex("01"), sig, salt_len)
  return (sig, ok, bad)

fn pss_verify_raw(pk: Any, msg: Bytes, sig: Bytes, salt_len: Int) -> Bool:
  return RSA_PSS.verify(pk, msg, sig, salt_len)
"#;

    let mut h = DualBackendHarness::new(src, 0x6305_0001);
    let mut rng = SplitMix64::new(0x6305_EEEE);

    let kp = h
        .call_and_assert_parity("rsa_keygen_2048", "oaep_keygen_2048", vec![], 42)
        .unwrap();
    let Value::Tuple(kp_items) = kp else {
        panic!("expected (pk, sk)");
    };
    let (pk, sk) = (kp_items[0].clone(), kp_items[1].clone());

    // OAEP: empty msg, 1-byte, max msg (256 - 66 = 190 bytes), wrong label, corrupted ct, truncated ct
    let oaep_cases = [
        (vec![], vec![]),
        (vec![0x00], b"lbl".to_vec()),
        (vec![0xFF; 190], b"max-len-label".to_vec()),
    ];
    for (idx, (msg, label)) in oaep_cases.iter().enumerate() {
        let v = h
            .call_and_assert_parity(
                &format!("oaep_edge_{idx}"),
                "oaep_rt",
                vec![
                    pk.clone(),
                    sk.clone(),
                    Value::Bytes(msg.clone()),
                    Value::Bytes(label.clone()),
                ],
                100 + idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));

        let ct = t[0].as_bytes().unwrap();
        // Wrong label -> None (Unit)
        let bad_lbl = h
            .call_and_assert_parity(
                &format!("oaep_wrong_lbl_{idx}"),
                "oaep_dec_raw",
                vec![
                    sk.clone(),
                    Value::Bytes(ct.clone()),
                    Value::Bytes(b"wrong-label".to_vec()),
                ],
                200 + idx as u64,
            )
            .unwrap();
        assert_eq!(bad_lbl, Value::Unit);

        // Corrupted ciphertext -> None (Unit)
        let mut bad_ct = ct;
        bad_ct[0] ^= 0x01;
        let bad_pad = h
            .call_and_assert_parity(
                &format!("oaep_corrupt_ct_{idx}"),
                "oaep_dec_raw",
                vec![
                    sk.clone(),
                    Value::Bytes(bad_ct),
                    Value::Bytes(label.clone()),
                ],
                300 + idx as u64,
            )
            .unwrap();
        assert_eq!(bad_pad, Value::Unit);
    }

    // Oversized OAEP message (191 bytes > max 190 for 2048-bit key) -> identical Err
    assert!(h
        .call_and_assert_parity(
            "oaep_oversized",
            "oaep_rt",
            vec![
                pk.clone(),
                sk.clone(),
                Value::Bytes(vec![0xAA; 191]),
                Value::Bytes(vec![]),
            ],
            350,
        )
        .is_err());

    // Truncated / empty / oversized ciphertext -> identical Unit (None)
    for bad_len in [0usize, 1, 65, 255, 257] {
        let rej = h
            .call_and_assert_parity(
                &format!("oaep_bad_ct_len_{bad_len}"),
                "oaep_dec_raw",
                vec![
                    sk.clone(),
                    Value::Bytes(vec![0x11; bad_len]),
                    Value::Bytes(vec![]),
                ],
                400 + bad_len as u64,
            )
            .unwrap();
        assert_eq!(rej, Value::Unit);
    }

    // Randomized OAEP & PSS trials
    for i in 0..25usize {
        let msg = rng.next_bytes_mod(31);
        let lbl = rng.next_bytes_mod(24);
        let vo = h
            .call_and_assert_parity(
                &format!("oaep_rand_{i}"),
                "oaep_rt",
                vec![
                    pk.clone(),
                    sk.clone(),
                    Value::Bytes(msg.clone()),
                    Value::Bytes(lbl),
                ],
                500 + i as u64,
            )
            .unwrap();
        let Value::Tuple(to) = vo else { panic!() };
        assert_eq!(to[2], Value::Bool(true));

        let salt_len = [0i128, 16, 32][i % 3];
        let vp = h
            .call_and_assert_parity(
                &format!("pss_rand_{i}"),
                "pss_rt",
                vec![
                    pk.clone(),
                    sk.clone(),
                    Value::Bytes(msg.clone()),
                    Value::Int(salt_len),
                ],
                600 + i as u64,
            )
            .unwrap();
        let Value::Tuple(tp) = vp else { panic!() };
        assert_eq!(tp[1], Value::Bool(true));
        assert_eq!(tp[2], Value::Bool(false));

        // Flip 1 bit in signature -> verify == false in both
        let mut bad_sig = tp[0].as_bytes().unwrap();
        let sig_len = bad_sig.len();
        bad_sig[i % sig_len] ^= 0x04;
        let vbad = h
            .call_and_assert_parity(
                &format!("pss_bad_sig_{i}"),
                "pss_verify_raw",
                vec![
                    pk.clone(),
                    Value::Bytes(msg),
                    Value::Bytes(bad_sig),
                    Value::Int(salt_len),
                ],
                700 + i as u64,
            )
            .unwrap();
        assert_eq!(vbad, Value::Bool(false));
    }

    // Malformed PSS signatures (empty, truncated, negative salt_len)
    for bad_len in [0usize, 1, 95, 97] {
        let r = h
            .call_and_assert_parity(
                &format!("pss_malformed_sig_{bad_len}"),
                "pss_verify_raw",
                vec![
                    pk.clone(),
                    Value::Bytes(b"msg".to_vec()),
                    Value::Bytes(vec![0xAB; bad_len]),
                    Value::Int(32),
                ],
                800 + bad_len as u64,
            )
            .unwrap();
        assert_eq!(r, Value::Bool(false));
    }
    let neg_salt = h
        .call_and_assert_parity(
            "pss_neg_salt",
            "pss_verify_raw",
            vec![
                pk,
                Value::Bytes(b"msg".to_vec()),
                Value::Bytes(vec![0u8; 96]),
                Value::Int(-1),
            ],
            899,
        )
        .unwrap();
    assert_eq!(neg_salt, Value::Bool(false));

    assert!(h.checks_run >= 95);
}

// ============================================================================
// 6. AST == VM: SHA256, SHA3_256, BLAKE3, HMAC_SHA256, Poseidon2
// ============================================================================

#[test]
fn parity_ast_vm_hashes_and_poseidon2() {
    let src = r#"
fn hash_bundle(key: Bytes, msg: Bytes) -> (Bytes, Bytes, Bytes, Bytes):
  let h1 = SHA256(msg)
  let h2 = SHA3_256(msg)
  let h3 = BLAKE3(msg)
  let h4 = HMAC_SHA256(key, msg)
  return (h1, h2, h3, h4)

fn poseidon2_ops(xs: Int[*], st: Int[*]) -> (Int, Int[*], Bool):
  let h = Poseidon2.hash(xs)
  let p = Poseidon2.permute(st)
  let inv = Poseidon2.permute_inv(p)
  let p_mod = Poseidon2.prime
  let st_norm = [ ((x % p_mod) + p_mod) % p_mod | x in st ]
  return (h, p, inv == st_norm)
"#;

    let mut h = DualBackendHarness::new(src, 0x6306_0001);
    let mut rng = SplitMix64::new(0x6306_FFFF);

    // Hash boundary lengths (empty, SHA-256/SHA-3/BLAKE3 block boundaries, 4096B) + 300 rand
    let edge_lens = [
        0usize, 1, 31, 32, 55, 56, 63, 64, 65, 127, 128, 135, 136, 137, 255, 256, 1024, 4096,
    ];
    for (idx, &len) in edge_lens.iter().enumerate() {
        let key = if idx % 2 == 0 {
            vec![]
        } else {
            rng.next_bytes(len.min(130))
        };
        let msg = if idx == 1 {
            vec![0x00; len]
        } else if idx == 2 {
            vec![0xFF; len]
        } else {
            rng.next_bytes(len)
        };
        let _ = h
            .call_and_assert_parity(
                &format!("hash_edge_{len}"),
                "hash_bundle",
                vec![Value::Bytes(key), Value::Bytes(msg)],
                idx as u64,
            )
            .unwrap();
    }
    for i in 0..300usize {
        let klen = (rng.next_u64() % 140) as usize;
        let mlen = (rng.next_u64() % 260) as usize;
        let key = rng.next_bytes(klen);
        let msg = rng.next_bytes(mlen);
        let _ = h
            .call_and_assert_parity(
                &format!("hash_rand_{i}"),
                "hash_bundle",
                vec![Value::Bytes(key), Value::Bytes(msg)],
                1000 + i as u64,
            )
            .unwrap();
    }

    // Poseidon2 over Goldilocks prime p = 2^64 - 2^32 + 1: edges 0, 1, p-1, p, p+1, -1 + 250 rand
    let gl_p: i128 = 0xFFFF_FFFF_0000_0001u64 as i128;
    let edge_elems: [i128; 8] = [0, 1, 2, gl_p - 1, gl_p, gl_p + 1, -1, -gl_p];
    for i in 0..edge_elems.len() {
        let xs: Vec<Value> = (0..5)
            .map(|j| Value::Int(edge_elems[(i + j) % edge_elems.len()]))
            .collect();
        let st: Vec<Value> = (0..8)
            .map(|j| Value::Int(edge_elems[(i + j) % edge_elems.len()]))
            .collect();
        let v = h
            .call_and_assert_parity(
                &format!("poseidon2_edge_{i}"),
                "poseidon2_ops",
                vec![Value::List(xs), Value::List(st)],
                2000 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    for i in 0..250usize {
        let n_in = (rng.next_u64() % 16) as usize;
        let xs: Vec<Value> = (0..n_in)
            .map(|_| Value::Int((rng.next_u64() % (gl_p as u64)) as i128))
            .collect();
        let st: Vec<Value> = (0..8)
            .map(|_| Value::Int((rng.next_u64() % (gl_p as u64)) as i128))
            .collect();
        let v = h
            .call_and_assert_parity(
                &format!("poseidon2_rand_{i}"),
                "poseidon2_ops",
                vec![Value::List(xs), Value::List(st)],
                3000 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }

    assert!(h.checks_run >= 570);
}

// ============================================================================
// 7. AST == VM: Shamir, Rabin, Paillier, GoldwasserMicali, ntt/intt
// ============================================================================

#[test]
fn parity_ast_vm_algebraic_pk_shamir_rabin_paillier_gm_ntt() {
    let src = r#"
fn shamir_rt(secret: Int, t: Int, n: Int, prime: Int) -> (Int, Bool):
  let shares = Shamir.split(secret, t, n, prime)
  let rec = Shamir.reconstruct(shares[0..t], prime)
  let expected = ((secret % prime) + prime) % prime
  return (rec, rec == expected)

fn rabin_rt(x: Int) -> (Int, Int, Bool):
  let (n, (p, q)) = Rabin.keygen(64)
  let sq = Rabin.eval(n, x)
  let root = Rabin.invert(p, q, sq)
  return (sq, root, Rabin.eval(n, root) == sq)

fn paillier_rt(m1: Int, m2: Int) -> (Int, Int, Bool):
  let (pk, sk) = Paillier.keygen(64)
  let n = pk[0]
  let c1 = Paillier.encrypt(pk, m1)
  let c2 = Paillier.encrypt(pk, m2)
  let d1 = Paillier.decrypt(sk, c1)
  let d2 = Paillier.decrypt(sk, c2)
  let c_sum = (c1 * c2) % (n * n)
  let d_sum = Paillier.decrypt(sk, c_sum)
  return (d1, d_sum, d_sum == (d1 + d2) % n)

fn gm_rt(bit_in: Any) -> (Int, Int):
  let (pk, sk) = GoldwasserMicali.keygen(64)
  let ct = GoldwasserMicali.encrypt(pk, bit_in)
  let dec = GoldwasserMicali.decrypt(sk, ct)
  return (ct, dec)

fn ntt_rt(coeffs: Int[*]) -> (Int[*], Int[*], Bool):
  let f = ntt(coeffs)
  let r = intt(f)
  let norm = [ ((c % 3329) + 3329) % 3329 | c in coeffs ]
  return (f, r, r == norm)
"#;

    let mut h = DualBackendHarness::new(src, 0x6307_0001);
    let mut rng = SplitMix64::new(0x6307_1234);

    // Shamir: edges 0, 1, p-1, p, p+1, -1 + 100 rand
    let p_shamir: i128 = 65537;
    for (idx, &sec) in [0i128, 1, p_shamir - 1, p_shamir, p_shamir + 1, -1]
        .iter()
        .enumerate()
    {
        let v = h
            .call_and_assert_parity(
                &format!("shamir_edge_{idx}"),
                "shamir_rt",
                vec![
                    Value::Int(sec),
                    Value::Int(3),
                    Value::Int(5),
                    Value::Int(p_shamir),
                ],
                idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[1], Value::Bool(true));
    }
    for i in 0..100usize {
        let sec = (rng.next_u64() % (p_shamir as u64)) as i128;
        let t_k = 2 + (i % 4) as i128;
        let n_k = t_k + 2;
        let v = h
            .call_and_assert_parity(
                &format!("shamir_rand_{i}"),
                "shamir_rt",
                vec![
                    Value::Int(sec),
                    Value::Int(t_k),
                    Value::Int(n_k),
                    Value::Int(p_shamir),
                ],
                100 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[1], Value::Bool(true));
    }

    // Rabin: edge 0, 1, 2, large + 25 rand
    for (idx, &x) in [0i128, 1, 2, 12345, 999_999_937].iter().enumerate() {
        let v = h
            .call_and_assert_parity(
                &format!("rabin_edge_{idx}"),
                "rabin_rt",
                vec![Value::Int(x)],
                500 + idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    for i in 0..25usize {
        let x = (rng.next_u64() & 0x7FFF_FFFF) as i128;
        let v = h
            .call_and_assert_parity(
                &format!("rabin_rand_{i}"),
                "rabin_rt",
                vec![Value::Int(x)],
                600 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }

    // Paillier: edge 0, 1, large + 25 rand
    for (idx, &(m1, m2)) in [(0i128, 0i128), (0, 1), (1, 1), (42, 999_999)].iter().enumerate() {
        let v = h
            .call_and_assert_parity(
                &format!("paillier_edge_{idx}"),
                "paillier_rt",
                vec![Value::Int(m1), Value::Int(m2)],
                700 + idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    for i in 0..25usize {
        let m1 = (rng.next_u64() & 0xFFFF_FFFF) as i128;
        let m2 = (rng.next_u64() & 0xFFFF_FFFF) as i128;
        let v = h
            .call_and_assert_parity(
                &format!("paillier_rand_{i}"),
                "paillier_rt",
                vec![Value::Int(m1), Value::Int(m2)],
                800 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }

    // Goldwasser-Micali: 0, 1, false, true, invalid bit 2
    for (idx, bit_val) in [
        Value::Int(0),
        Value::Int(1),
        Value::Bool(false),
        Value::Bool(true),
    ]
    .into_iter()
    .enumerate()
    {
        let expected = if idx % 2 == 0 { 0 } else { 1 };
        let v = h
            .call_and_assert_parity(
                &format!("gm_valid_{idx}"),
                "gm_rt",
                vec![bit_val],
                900 + idx as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[1], Value::Int(expected));
    }
    assert!(h
        .call_and_assert_parity("gm_bad_bit", "gm_rt", vec![Value::Int(2)], 950)
        .is_err());

    // NTT / INTT: all valid lengths 2..=256 (edge coeffs 0, 1, q-1, q, -1, -q + 100 rand) + invalid lengths
    let edge_coeffs = [0i128, 1, 3328, 3329, 3330, -1, -3329];
    for &n in &[2usize, 4, 8, 16, 32, 64, 128, 256] {
        let poly: Vec<Value> = (0..n)
            .map(|j| Value::Int(edge_coeffs[j % edge_coeffs.len()]))
            .collect();
        let v = h
            .call_and_assert_parity(
                &format!("ntt_edge_{n}"),
                "ntt_rt",
                vec![Value::List(poly)],
                1000 + n as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    for i in 0..100usize {
        let n = 1usize << (1 + (i % 8));
        let poly: Vec<Value> = (0..n)
            .map(|_| Value::Int(((rng.next_u64() % 10_000) as i128) - 3329))
            .collect();
        let v = h
            .call_and_assert_parity(
                &format!("ntt_rand_{i}"),
                "ntt_rt",
                vec![Value::List(poly)],
                2000 + i as u64,
            )
            .unwrap();
        let Value::Tuple(t) = v else { panic!() };
        assert_eq!(t[2], Value::Bool(true));
    }
    for bad_n in [0usize, 1, 3, 5, 512] {
        let poly = vec![Value::Int(1); bad_n];
        assert!(h
            .call_and_assert_parity(
                &format!("ntt_bad_len_{bad_n}"),
                "ntt_rt",
                vec![Value::List(poly)],
                3000 + bad_n as u64,
            )
            .is_err());
    }

    assert!(h.checks_run >= 280);
}

// ============================================================================
// 8. CPU Scalar Reference vs. `pulp` SIMD & GPU-Fallback Kernels
// ============================================================================

/// Pure scalar schoolbook DFT over Z_3329 (reference ground truth for `ntt_3329` / `ntt_mod3329`).
fn scalar_dft_3329(coeffs: &[i64]) -> Vec<i64> {
    let n = coeffs.len();
    let step = (256 / n) as u64;
    let w = mod_pow_3329(zeta_256(), step);
    let mut out = vec![0i64; n];
    for k in 0..n {
        let mut acc = 0i64;
        let wk = mod_pow_3329(w, k as u64);
        let mut wkj = 1i64;
        for &c in coeffs {
            let cn = c.rem_euclid(NTT_Q);
            acc = (acc + cn * wkj) % NTT_Q;
            wkj = (wkj * wk) % NTT_Q;
        }
        out[k] = acc;
    }
    out
}

/// Pure scalar sequential domain-separated BLAKE3 Merkle root (reference ground truth).
fn scalar_merkle_root_blake3(leaves: &[Vec<u8>]) -> Vec<u8> {
    if leaves.is_empty() {
        return blake3::hash(b"").as_bytes().to_vec();
    }
    let mut level: Vec<[u8; 32]> = leaves
        .iter()
        .map(|leaf| {
            let mut h = blake3::Hasher::new();
            h.update(&[0x00]);
            h.update(&(leaf.len() as u64).to_be_bytes());
            h.update(leaf);
            *h.finalize().as_bytes()
        })
        .collect();
    while level.len() > 1 {
        let mut next = Vec::with_capacity((level.len() + 1) / 2);
        for chunk in level.chunks(2) {
            if chunk.len() == 2 {
                let mut h = blake3::Hasher::new();
                h.update(&[0x01]);
                h.update(&chunk[0]);
                h.update(&chunk[1]);
                next.push(*h.finalize().as_bytes());
            } else {
                next.push(chunk[0]);
            }
        }
        level = next;
    }
    level[0].to_vec()
}

/// Pure scalar algebraic GF(2^8) NIST FIPS 197 AES S-box (reference ground truth).
fn scalar_aes_sbox_byte(x: u8) -> u8 {
    fn gf_mul(mut a: u8, mut b: u8) -> u8 {
        let mut p = 0u8;
        for _ in 0..8 {
            if (b & 1) != 0 {
                p ^= a;
            }
            let hi = a & 0x80;
            a <<= 1;
            if hi != 0 {
                a ^= 0x1B;
            }
            b >>= 1;
        }
        p
    }
    // x^254 in GF(2^8) (maps 0 -> 0, x != 0 -> x^-1)
    let mut inv = 1u8;
    let mut base = x;
    let mut exp = 254u8;
    while exp > 0 {
        if (exp & 1) != 0 {
            inv = gf_mul(inv, base);
        }
        base = gf_mul(base, base);
        exp >>= 1;
    }
    if x == 0 {
        inv = 0;
    }
    inv ^ inv.rotate_left(1) ^ inv.rotate_left(2) ^ inv.rotate_left(3) ^ inv.rotate_left(4) ^ 0x63
}

/// Pure scalar ChaCha20 quarter-round (reference ground truth).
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
fn parity_cpu_scalar_vs_simd_and_gpu_fallback_kernels() {
    let mut rng = SplitMix64::new(0x6308_9999);
    let mut parity_assertions = 0usize;

    // 1. NTT / INTT: Scalar O(n^2) DFT vs CPU Rayon vs KernelConfig::{Cpu, Auto, Gpu}
    let edge_vals = [0i64, 1, NTT_Q - 1, NTT_Q, NTT_Q + 1, -1, -NTT_Q, 12345];
    for &n in &[2usize, 4, 8, 16, 32, 64, 128, 256] {
        // Edge-case polynomial
        let edge_poly: Vec<i64> = (0..n).map(|i| edge_vals[i % edge_vals.len()]).collect();
        let ref_dft = scalar_dft_3329(&edge_poly);
        let cpu_ntt = ntt_3329(&edge_poly).unwrap();
        let (gpu_ntt, _) = ntt_3329_with_device(&edge_poly, "gpu").unwrap();
        let k_cpu = ntt_mod3329(&edge_poly, KernelConfig::cpu()).unwrap().value;
        let k_gpu = ntt_mod3329(&edge_poly, KernelConfig::gpu()).unwrap().value;
        assert_eq!(cpu_ntt, ref_dft, "NTT edge mismatch n={n}");
        assert_eq!(gpu_ntt, ref_dft, "NTT gpu-fallback edge mismatch n={n}");
        assert_eq!(k_cpu, ref_dft);
        assert_eq!(k_gpu, ref_dft);

        let expected_back: Vec<i64> = edge_poly.iter().map(|&c| c.rem_euclid(NTT_Q)).collect();
        let cpu_back = intt_3329(&cpu_ntt).unwrap();
        let (gpu_back, _) = intt_3329_with_device(&gpu_ntt, "gpu").unwrap();
        let ki_cpu = intt_mod3329(&cpu_ntt, KernelConfig::cpu()).unwrap().value;
        let ki_gpu = intt_mod3329(&gpu_ntt, KernelConfig::gpu()).unwrap().value;
        assert_eq!(cpu_back, expected_back);
        assert_eq!(gpu_back, expected_back);
        assert_eq!(ki_cpu, expected_back);
        assert_eq!(ki_gpu, expected_back);
        parity_assertions += 8;

        // 16 randomized polynomials per length (128 polynomials total)
        for _ in 0..16 {
            let poly: Vec<i64> = (0..n)
                .map(|_| ((rng.next_u64() % 20_000) as i64) - 5_000)
                .collect();
            let ref_f = scalar_dft_3329(&poly);
            let got_cpu = ntt_mod3329(&poly, KernelConfig::cpu()).unwrap().value;
            let got_gpu = ntt_mod3329(&poly, KernelConfig::gpu()).unwrap().value;
            assert_eq!(got_cpu, ref_f);
            assert_eq!(got_gpu, ref_f);

            let back_cpu = intt_mod3329(&got_cpu, KernelConfig::cpu()).unwrap().value;
            let back_gpu = intt_mod3329(&got_gpu, KernelConfig::gpu()).unwrap().value;
            let norm: Vec<i64> = poly.iter().map(|&c| c.rem_euclid(NTT_Q)).collect();
            assert_eq!(back_cpu, norm);
            assert_eq!(back_gpu, norm);
            parity_assertions += 4;
        }
    }

    // 2. Merkle Root: Scalar sequential BLAKE3 tree vs parallel CPU vs GPU fallback
    for &leaf_count in &[0usize, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 33, 64, 129] {
        let leaves: Vec<Vec<u8>> = (0..leaf_count)
            .map(|i| {
                if i == 0 {
                    vec![]
                } else {
                    rng.next_bytes_mod(96)
                }
            })
            .collect();
        let ref_root = scalar_merkle_root_blake3(&leaves);
        let par_root = merkle_root_blake3(&leaves);
        let (cpu_root, _) = merkle_root_blake3_with_device(&leaves, "cpu");
        let (gpu_root, _) = merkle_root_blake3_with_device(&leaves, "gpu");
        assert_eq!(par_root, ref_root, "merkle_root mismatch for {leaf_count} leaves");
        assert_eq!(cpu_root, ref_root);
        assert_eq!(gpu_root, ref_root);
        parity_assertions += 3;
    }

    // 3. Batch EC Scalar Mul (P256 & Ristretto255): Sequential vs Rayon Batch vs GPU fallback
    let p256_n = p256_order();
    let ris_l = ristretto_order();
    let high_bit: BigInt = (BigInt::from(1u8) << 255usize) | BigInt::from(1u8);
    let mut scalars = vec![
        BigInt::from(0),
        BigInt::from(1),
        BigInt::from(-1),
        &p256_n - BigInt::from(1),
        p256_n.clone(),
        &p256_n + BigInt::from(1),
        &ris_l - BigInt::from(1),
        ris_l.clone(),
        high_bit,
    ];
    for _ in 0..191 {
        scalars.push(rng.next_bigint_256());
    }

    let g_p256 = curve_generator("P256");
    let seq_p256: Vec<Value> = scalars
        .iter()
        .map(|s| ec_scalar_mul(&g_p256, s).unwrap())
        .collect();
    let par_p256 = batch_ec_mul_p256(&scalars);
    let (gpu_p256, _) = batch_ec_mul_p256_with_device(&scalars, "gpu");
    for i in 0..scalars.len() {
        assert!(values_equal(&seq_p256[i], &par_p256[i]));
        assert!(values_equal(&seq_p256[i], &gpu_p256[i]));
    }
    parity_assertions += scalars.len() * 2;

    let g_ris = curve_generator("Ristretto255");
    let seq_ris: Vec<Value> = scalars
        .iter()
        .map(|s| ec_scalar_mul(&g_ris, s).unwrap())
        .collect();
    let par_ris = batch_ec_mul_ristretto(&scalars);
    let (gpu_ris, _) = batch_ec_mul_ristretto_with_device(&scalars, "gpu");
    for i in 0..scalars.len() {
        assert!(values_equal(&seq_ris[i], &par_ris[i]));
        assert!(values_equal(&seq_ris[i], &gpu_ris[i]));
    }
    parity_assertions += scalars.len() * 2;

    // 4. Bitsliced AES S-box: Scalar GF(2^8) vs pulp SIMD vs KernelConfig::{Cpu, Gpu}
    let all_bytes: Vec<u8> = (0u8..=255u8).collect();
    let ref_all: Vec<u8> = all_bytes.iter().map(|&b| scalar_aes_sbox_byte(b)).collect();
    assert_eq!(simd_bitslice_aes_sbox_batch(&all_bytes), ref_all);
    assert_eq!(
        batch_aes_sbox_sweep(&all_bytes, KernelConfig::cpu()).value,
        ref_all
    );
    assert_eq!(
        batch_aes_sbox_sweep(&all_bytes, KernelConfig::gpu()).value,
        ref_all
    );
    parity_assertions += 256 * 3;

    // Unaligned lengths 0..=260 + 4096-byte randomized sweep
    for len in [0usize, 1, 7, 15, 16, 17, 63, 64, 65, 127, 128, 129, 255, 257, 4096] {
        let inp = rng.next_bytes(len);
        let expected: Vec<u8> = inp.iter().map(|&b| scalar_aes_sbox_byte(b)).collect();
        assert_eq!(simd_bitslice_aes_sbox_batch(&inp), expected);
        assert_eq!(
            batch_aes_sbox_sweep(&inp, KernelConfig::gpu()).value,
            expected
        );
        parity_assertions += 2;
    }

    // 5. SIMD XOR, Mod-3329 Add/Sub, and ARX ChaCha QR Sweep vs Scalar Reference
    for &len in &[0usize, 1, 7, 15, 16, 17, 31, 32, 33, 64, 257, 1025] {
        let a_b = rng.next_bytes(len);
        let b_b = rng.next_bytes(len);
        let ref_xor: Vec<u8> = a_b.iter().zip(b_b.iter()).map(|(&x, &y)| x ^ y).collect();
        assert_eq!(simd_xor_bytes(&a_b, &b_b), ref_xor);
        assert_eq!(batch_xor(&a_b, &b_b, KernelConfig::gpu()).value, ref_xor);

        let a_u16: Vec<u16> = (0..len)
            .map(|i| match i % 6 {
                0 => 0,
                1 => 3328,
                2 => 3329,
                3 => u16::MAX,
                _ => (rng.next_u64() & 0xFFFF) as u16,
            })
            .collect();
        let b_u16: Vec<u16> = (0..len)
            .map(|i| match i % 5 {
                0 => 0,
                1 => 3328,
                2 => 6658,
                _ => (rng.next_u64() & 0xFFFF) as u16,
            })
            .collect();
        let ref_add: Vec<u16> = a_u16
            .iter()
            .zip(b_u16.iter())
            .map(|(&x, &y)| (((x as u32) + (y as u32)) % 3329) as u16)
            .collect();
        let ref_sub: Vec<u16> = a_u16
            .iter()
            .zip(b_u16.iter())
            .map(|(&x, &y)| (((x % 3329) as i32 - (y % 3329) as i32).rem_euclid(3329)) as u16)
            .collect();
        assert_eq!(simd_batch_add_mod3329(&a_u16, &b_u16), ref_add);
        assert_eq!(
            batch_add_mod3329(&a_u16, &b_u16, KernelConfig::gpu()).value,
            ref_add
        );
        assert_eq!(simd_batch_sub_mod3329(&a_u16, &b_u16), ref_sub);
        parity_assertions += 5;
    }

    let qr_states: Vec<[u32; 4]> = (0..513)
        .map(|i| {
            if i == 0 {
                [0, 0, 0, 0]
            } else if i == 1 {
                [u32::MAX, u32::MAX, u32::MAX, u32::MAX]
            } else {
                [
                    rng.next_u64() as u32,
                    rng.next_u64() as u32,
                    rng.next_u64() as u32,
                    rng.next_u64() as u32,
                ]
            }
        })
        .collect();
    let ref_qr: Vec<[u32; 4]> = qr_states.iter().map(|&s| scalar_chacha_qr(s)).collect();
    assert_eq!(simd_arx_chacha_qr_sweep(&qr_states), ref_qr);
    assert_eq!(
        batch_arx_qr_sweep(&qr_states, KernelConfig::gpu()).value,
        ref_qr
    );
    parity_assertions += qr_states.len() * 2;

    eprintln!("[phase6_zero_seam_parity] CPU scalar vs SIMD/GPU-fallback assertions: {parity_assertions}");
    assert!(parity_assertions >= 3000);
}

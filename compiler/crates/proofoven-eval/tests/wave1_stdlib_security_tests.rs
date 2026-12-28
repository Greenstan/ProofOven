#![forbid(unsafe_code)]

//! Wave 1 Track 4 — Rust-Core Stdlib P0 Security & Correctness Regression Suite:
//! - STD-01: Real NIST P-384 (`secp384r1`) curve and wiring (`P384`, `Curve.P384`, `std.ec.P384`)
//! - STD-02: Baillie-PSW `is_prime_big` rejecting 2..37 strong pseudoprimes
//! - STD-03: Exact BigInt `min` / `max` without 53-bit `f64` truncation
//! - STD-04: `iO.sw_pke_keygen` public key contains zero secret-key leakage (3-way parity)
//! - STD-05: Real Schnorr 2-transcript rewinding `ZKP.extract` & witness-free HVZK `ZKP.sim_prove`
//! - STD-06: Real cryptographic `ElGamal.ThresholdExp.*` with zero ambient variable lookups
//! - STD-07: Clean `Err` (no panic) on modulus `<= 0` across polynomial & matrix math
//! - STD-13: Secure RSA defaults (2048-bit default/min, 4096-bit max, explicit insecure opt-in)
//! - STD-20: RFC 9380 `BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_` `BLS12_381.hash_to_g1`

use ark_bls12_381::{Fq, G1Affine};
use ark_ec::AffineRepr;
use ark_ff::PrimeField;
use ark_serialize::CanonicalDeserialize;
use num_bigint::BigInt;
use proofoven_eval::stdlib::crypto::{
    bls_hash_to_g1_affine_with_dst, p256_order, p384_order, p384_prime, BLS_SIG_G1_RFC9380_DST,
};
use proofoven_eval::stdlib::math::is_prime_big;
use proofoven_eval::stdlib::self_hosted::{with_mode, SelfHostedMode};
use proofoven_eval::stdlib::{call_builtin, parse_raw_bigint, values_equal};
use proofoven_eval::{roast_file, run_tests, EvalOptions, EvalSession, Value};
use proofoven_syntax::parse;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn eval_ok(src: &str, opts: EvalOptions) -> Value {
    let ast = parse_ok(src);
    roast_file(&ast, opts)
        .unwrap_or_else(|e| panic!("eval failed: {e}"))
        .last_value
}

fn eval_err(src: &str) -> String {
    let ast = parse_ok(src);
    roast_file(&ast, EvalOptions::default())
        .expect_err(&format!("expected error for:\n{src}"))
}

fn contains_secret_bytes(val: &Value, secret: &[u8]) -> bool {
    match val {
        Value::Bytes(bs) => {
            bs.as_slice() == secret
                || (!secret.is_empty() && bs.windows(secret.len()).any(|w| w == secret))
        }
        Value::Str(s) => {
            let bs = s.as_bytes();
            bs == secret || (!secret.is_empty() && bs.windows(secret.len()).any(|w| w == secret))
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            xs.iter().any(|x| contains_secret_bytes(x, secret))
        }
        Value::Map(m) => m.values().any(|v| contains_secret_bytes(v, secret)),
        _ => false,
    }
}

// ============================================================================
// STD-01: Real NIST P-384 (`secp384r1`)
// ============================================================================

#[test]
fn std01_nist_p384_real_curve_and_wiring() {
    // Independent FIPS 186-5 / SEC 2 parameter checks at the Rust boundary
    let expected_p = parse_raw_bigint(
        "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
    )
    .unwrap();
    let expected_n = parse_raw_bigint(
        "0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    )
    .unwrap();
    assert_eq!(p384_prime(), expected_p);
    assert_eq!(p384_order(), expected_n);
    assert_ne!(p384_order(), p256_order());

    let src = r#"
test "STD-01: NIST P-384 parameters, operators, methods, and serialization":
  // Wiring parity across P384, Curve.P384, and std.ec.P384
  assert(Curve.P384.order() != P256.order())
  assert(P384.order() == Curve.P384.order())
  assert(P384.order() == std.ec.P384.order())
  assert(P384.prime() == 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff)
  assert(P384.order() == 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973)

  let G = Curve.P384.generator()
  let O = Curve.P384.identity()
  let n = Curve.P384.order()
  assert(G == P384.G)
  assert(G == std.ec.P384.generator())
  assert(O == P384.O)
  assert(P384.is_on_curve(G))
  assert(P384.is_on_curve(O))
  assert(!P384.is_on_curve(P256.G))

  // Group law: n * G == O, G + G == 2 * G, (n - 1) * G == -G
  assert(n * G == O)
  assert(P384.mul(n, G) == O)
  assert(P384.scalar_mul(G, n) == O)
  assert(G + G == 2 * G)
  assert(P384.add(G, G) == P384.mul(2, G))
  assert(P384.neg(G) == -G)
  assert(G + (-G) == O)
  assert(G - G == O)
  assert((n - 1) * G == -G)
  assert((-5) * G + 5 * G == O)

  // Independent reference vectors for 2*G and 3*G on secp384r1
  let G2 = 2 * G
  assert(G2.x == 0x08d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61)
  assert(G2.y == 0x8e80f1fa5b1b3cedb7bfe8dffd6dba74b275d875bc6cc43e904e505f256ab4255ffd43e94d39e22d61501e700a940e80)
  let G3 = 3 * G
  assert(G3.x == 0x077a41d4606ffa1464793c7e5fdc7d98cb9d3910202dcd06bea4f240d3566da6b408bbae5026580d02d7e5c70500c831)
  assert(G3.y == 0xc995f7ca0b0c42837d0bbe9602a9fc998520b41c85115aa5f7684c0edc111eacc24abd6be4b5d298b65f28600a2f1df1)
  assert(G2 + G == G3)
  assert(P384.is_on_curve(G3))

  // Distributivity with large scalars
  let a = 0x123456789abcdef0123456789abcdef0123456789abcdef0
  let b = 0xfedcba9876543210fedcba9876543210fedcba9876543210
  assert(a * G + b * G == (a + b) * G)
  assert(a * (b * G) == (a * b) * G)

  // SEC1 byte serialization roundtrip (uncompressed 97-byte + 1-byte infinity)
  let g_bs = P384.to_bytes(G)
  assert(len(g_bs) == 97)
  assert(P384.from_bytes(g_bs) == G)

  let g3_bs = P384.to_bytes(G3)
  assert(len(g3_bs) == 97)
  assert(P384.from_bytes(g3_bs) == G3)

  let o_bs = P384.to_bytes(O)
  assert(len(o_bs) == 1)
  assert(P384.from_bytes(o_bs) == O)

  // Compressed 49-byte SEC1 decoding of G (Gy is odd -> prefix 0x03)
  let g_comp = Hex("03") || to_bytes_be(G.x, 48)
  assert(P384.from_bytes(g_comp) == G)
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).unwrap();
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].passed, "{:?}", outcomes[0].error);

    // Off-curve SEC1 bytes must be rejected
    let bad_err = eval_err(
        r#"
let bad = Hex("04") || to_bytes_be(1, 48) || to_bytes_be(2, 48)
P384.from_bytes(bad)
"#,
    );
    assert!(bad_err.contains("not on NIST P-384"), "unexpected error: {bad_err}");
}

// ============================================================================
// STD-02: Real Baillie-PSW `is_prime_big`
// ============================================================================

#[test]
fn std02_baillie_psw_primality_and_pseudoprime_rejection() {
    // Both well-known strong pseudoprimes to bases 2..37 (Sorenson & Webster 2015) MUST be rejected!
    let psp1: BigInt = "318665857834031151167461".parse().unwrap();
    let psp2: BigInt = "3317044064679887385961981".parse().unwrap();
    assert!(!is_prime_big(&psp1), "2..37 pseudoprime {psp1} must be composite");
    assert!(!is_prime_big(&psp2), "2..41 pseudoprime {psp2} must be composite");

    // Edge cases, Carmichael numbers, strong base-2 pseudoprimes, and perfect squares
    for comp in [
        "-7",
        "0",
        "1",
        "4",
        "9",
        "15",
        "91",
        "121",
        "561",
        "1105",
        "1729",
        "2047",
        "3277",
        "4033",
        "10201",       // 101^2
        "41041",       // Carmichael
        "341550071728321", // MR base 2..17 pseudoprime
        "1000006000009",   // 1000003^2
    ] {
        let n: BigInt = comp.parse().unwrap();
        assert!(!is_prime_big(&n), "composite {comp} falsely marked prime");
    }

    // Real primes: small primes, Mersenne primes, NIST P-256 / P-384 primes & orders
    for prime in [
        "2",
        "3",
        "5",
        "7",
        "11",
        "97",
        "101",
        "1009",
        "65537",
        "2147483647",                             // 2^31 - 1
        "2305843009213693951",                    // 2^61 - 1
        "618970019642690137449562111",            // 2^89 - 1
        "162259276829213363391578010288127",      // 2^107 - 1
        "170141183460469231731687303715884105727", // 2^127 - 1
    ] {
        let n: BigInt = prime.parse().unwrap();
        assert!(is_prime_big(&n), "real prime {prime} falsely rejected");
    }
    assert!(is_prime_big(&p256_order()));
    assert!(is_prime_big(&p384_prime()));
    assert!(is_prime_big(&p384_order()));

    // Verify from ProofOven language runtime
    let src = r#"
assert(!is_prime(318665857834031151167461))
assert(!is_prime(3317044064679887385961981))
assert(is_prime(170141183460469231731687303715884105727))
assert(is_prime(P384.prime()))
assert(is_prime(P384.order()))
true
"#;
    assert_eq!(eval_ok(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// STD-03: Exact BigInt `min` / `max` Comparison
// ============================================================================

#[test]
fn std03_exact_bigint_min_max_beyond_f64_precision() {
    let src = r#"
// 53-bit IEEE-754 boundary: 2^53 = 9007199254740992, 2^53 + 1 = 9007199254740993
assert(min([9007199254740993, 9007199254740992]) == 9007199254740992)
assert(max([9007199254740993, 9007199254740992]) == 9007199254740993)
assert(min(9007199254740993, 9007199254740992) == 9007199254740992)
assert(max(9007199254740993, 9007199254740992) == 9007199254740993)

// 256-bit BigInts differing only in the lowest bit
let big_lo = 0x8000000000000000000000000000000000000000000000000000000000000000
let big_hi = big_lo + 1
let big_neg_lo = -big_hi
let big_neg_hi = -big_lo
assert(min([big_hi, big_lo]) == big_lo)
assert(max([big_lo, big_hi]) == big_hi)
assert(min([big_neg_hi, big_neg_lo]) == big_neg_lo)
assert(max([big_neg_lo, big_neg_hi]) == big_neg_hi)

// Float fallback continues to work cleanly
assert(min([1.5, -0.25, 3.0]) == -0.25)
assert(max(1, 2.5, 2) == 2.5)
true
"#;
    assert_eq!(eval_ok(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// STD-04: `iO.sw_pke_keygen` No Secret Key Leak + 3-Way Parity
// ============================================================================

#[test]
fn std04_io_sw_pke_no_secret_key_leak_and_3way_parity() {
    let opts = EvalOptions {
        seed: 0x57_04_2026,
        ..Default::default()
    };

    let run_mode = |mode: SelfHostedMode, use_vm: bool| {
        with_mode(mode, || {
            let mut s = EvalSession::new(opts.clone()).with_vm(use_vm);
            let kp = call_builtin("iO.sw_pke_keygen", &[], &[], &mut s).unwrap();
            let Value::Tuple(parts) = &kp else {
                panic!("expected (pk, sk) tuple");
            };
            let (pk, sk) = (parts[0].clone(), parts[1].clone());
            let ct = call_builtin(
                "iO.sw_pke_encrypt",
                &[pk.clone(), Value::Str("secret-sw-pke-msg".into())],
                &[],
                &mut s,
            )
            .unwrap();
            let pt = call_builtin("iO.sw_pke_decrypt", &[sk.clone(), ct.clone()], &[], &mut s)
                .unwrap();
            (pk, sk, ct, pt)
        })
    };

    let (pk_vm, sk_vm, ct_vm, pt_vm) = run_mode(SelfHostedMode::SelfHosted, true);
    let (pk_ast, sk_ast, ct_ast, pt_ast) = run_mode(SelfHostedMode::SelfHosted, false);
    let (pk_ref, sk_ref, ct_ref, pt_ref) = run_mode(SelfHostedMode::RustReference, true);

    // Bit-exact 3-way parity across SelfHosted(VM), SelfHosted(AST), and RustReference
    assert!(values_equal(&pk_vm, &pk_ref));
    assert!(values_equal(&pk_ast, &pk_ref));
    assert!(values_equal(&sk_vm, &sk_ref));
    assert!(values_equal(&sk_ast, &sk_ref));
    assert!(values_equal(&ct_vm, &ct_ref));
    assert!(values_equal(&ct_ast, &ct_ref));
    assert_eq!(pt_vm, Value::Str("secret-sw-pke-msg".into()));
    assert_eq!(pt_ast, Value::Str("secret-sw-pke-msg".into()));
    assert_eq!(pt_ref, Value::Str("secret-sw-pke-msg".into()));

    // Verify ZERO secret-key leakage in pk
    let Value::Map(pk_map) = &pk_vm else {
        panic!("expected pk map");
    };
    let Value::Map(sk_map) = &sk_vm else {
        panic!("expected sk map");
    };
    assert!(
        pk_map.get("__obf_prf_key").is_none(),
        "SW_PKE_PK must NOT expose __obf_prf_key"
    );
    let sk_bytes = sk_map.get("prf_key").unwrap().as_bytes().unwrap();
    assert_eq!(sk_bytes.len(), 32);
    assert!(
        !contains_secret_bytes(&pk_vm, &sk_bytes),
        "SW_PKE_PK must NOT contain any copy of sk.prf_key"
    );

    // Passing pk as sk to decrypt must fail cleanly, and forged handle must be rejected by encrypt
    let mut s = EvalSession::new(opts);
    assert!(call_builtin("iO.sw_pke_decrypt", &[pk_vm.clone(), ct_vm], &[], &mut s).is_err());

    let mut forged_pk = pk_map.clone();
    forged_pk.insert("obf_handle".to_string(), Value::Bytes(vec![0xAA; 32]));
    assert!(
        call_builtin(
            "iO.sw_pke_encrypt",
            &[Value::Map(forged_pk), Value::Str("x".into())],
            &[],
            &mut s,
        )
        .is_err()
    );
}

// ============================================================================
// STD-05: Real `ZKP.extract` & Witness-Free HVZK `ZKP.sim_prove`
// ============================================================================

#[test]
fn std05_zkp_extract_rewinding_and_hvzk_sim_prove() {
    // Old broken identity behavior `ZKP.extract(42) == 42` MUST error!
    let err = eval_err("ZKP.extract(42)");
    assert!(
        err.contains("ZKP.extract"),
        "expected ZKP.extract error, got: {err}"
    );

    // Real 2-transcript Schnorr rewinding recovers exact witness x
    let src = r#"
test "STD-05: Schnorr 2-transcript rewinding extraction & HVZK simulation":
  let l = Ristretto255.order()
  let G = Ristretto255.generator()
  let x = 98765432109876543210987654321 % l
  let pk = x * G
  let k = 123456789123456789123456789 % l
  let R = k * G
  let c1 = 104729
  let c2 = 1299709
  let z1 = (k + c1 * x) % l
  let z2 = (k + c2 * x) % l

  // Shorthand transcript format with stmt = pk
  let p1 = { "R": R, "c": c1, "z": z1 }
  let p2 = { "R": R, "c": c2, "z": z2 }
  let extracted = ZKP.extract(pk, p1, p2)
  assert(extracted == x)

  // Canonical ZKProof format with explicit statement & tag
  let stmt = ("auth", 42)
  let sh = SHA256(Utf8("auth") || to_bytes_be(42, 1))
  let q1 = {
    "__type": "ZKProof",
    "tag": "schnorr",
    "public_key": pk,
    "commit": R,
    "challenge": to_bytes_le(c1, 32),
    "response": to_bytes_le(z1, 32),
    "stmt_hash": sh
  }
  let q2 = {
    "__type": "ZKProof",
    "tag": "schnorr",
    "public_key": pk,
    "commit": R,
    "challenge": to_bytes_le(c2, 32),
    "response": to_bytes_le(z2, 32),
    "stmt_hash": sh
  }
  assert(ZKP.extract("schnorr", stmt, q1, q2) == x)

  // Witness-free HVZK simulation (takes ONLY stmt and pk, NEVER witness x)
  let sim1 = ZKP.sim_prove("login-stmt", pk)
  let sim2 = ZKP.sim_prove("custom-dom", "login-stmt", pk)
  assert(sim1.simulated == true)
  assert(sim1.tag == "sigma")
  assert(sim2.simulated == true)
  assert(sim2.tag == "custom-dom")
  assert(sim1.challenge != sim2.challenge)
  // Sound Fiat-Shamir verifier must reject unprogrammed simulated proofs
  assert(!ZKP.verify("login-stmt", sim1))
  assert(!ZKP.verify("custom-dom", "login-stmt", sim2))
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).unwrap();
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].passed, "{:?}", outcomes[0].error);

    // Verify the simulated transcript satisfies the exact Schnorr Sigma equation z*G == R + c*pk
    let mut s = EvalSession::new(EvalOptions {
        seed: 55_05,
        ..Default::default()
    });
    let g = proofoven_eval::stdlib::crypto::curve_generator("Ristretto255");
    let pk = proofoven_eval::stdlib::crypto::ec_scalar_mul(&g, &BigInt::from(777_777u64)).unwrap();
    let sim = call_builtin(
        "ZKP.sim_prove",
        &[Value::Str("hvzk-stmt".into()), pk.clone()],
        &[],
        &mut s,
    )
    .unwrap();
    let Value::Map(sm) = sim else {
        panic!("expected simulated proof map");
    };
    let r_bytes = sm.get("commit").unwrap().as_bytes().unwrap();
    let c_bytes = sm.get("challenge").unwrap().as_bytes().unwrap();
    let z_bytes = sm.get("response").unwrap().as_bytes().unwrap();
    let c = BigInt::from_bytes_le(num_bigint::Sign::Plus, &c_bytes);
    let z = BigInt::from_bytes_le(num_bigint::Sign::Plus, &z_bytes);
    // Construct a second transcript with same R? No: verify directly via ZKP.extract trick:
    // Re-checking R = z*G - c*pk via Ristretto255 group arithmetic:
    let lhs = proofoven_eval::stdlib::crypto::ec_scalar_mul(&g, &z).unwrap();
    let c_pk = proofoven_eval::stdlib::crypto::ec_scalar_mul(&pk, &c).unwrap();
    let expected_r = proofoven_eval::stdlib::crypto::ec_add(
        &lhs,
        &proofoven_eval::stdlib::crypto::ec_neg(&c_pk).unwrap(),
    )
    .unwrap();
    let expected_r_bytes =
        proofoven_eval::stdlib::crypto::ristretto_point_to_zkp_bytes(&expected_r).unwrap();
    assert_eq!(
        r_bytes.as_slice(),
        expected_r_bytes.as_slice(),
        "HVZK simulated proof must satisfy exact Schnorr equation z*G == R + c*pk"
    );

    // Rewinding failure cases MUST return Err
    assert!(eval_err(
        r#"
let l = Ristretto255.order()
let G = Ristretto255.G
let x = 55
let pk = x * G
let R = 77 * G
let p1 = { "R": R, "c": 10, "z": (77 + 10 * x) % l }
ZKP.extract(pk, p1, p1)
"#
    )
    .contains("distinct challenges"));

    assert!(eval_err(
        r#"
let l = Ristretto255.order()
let G = Ristretto255.G
let x = 55
let pk = x * G
let p1 = { "R": 77 * G, "c": 10, "z": (77 + 10 * x) % l }
let p2 = { "R": 88 * G, "c": 11, "z": (88 + 11 * x) % l }
ZKP.extract(pk, p1, p2)
"#
    )
    .contains("same commitment"));

    // sim_prove rejects scalar witness in place of public key
    assert!(eval_err("ZKP.sim_prove(\"stmt\", 12345)").contains("Ristretto255"));
}

// ============================================================================
// STD-06: Real Cryptographic `ElGamal.ThresholdExp.*` (No Ambient Var Mock)
// ============================================================================

#[test]
fn std06_threshold_exp_real_crypto_no_ambient_vars() {
    let src = r#"
test "STD-06: real ThresholdExp over Ristretto255, P256, and P384 with zero ambient var coupling":
  // Decoy ambient variables that the old mock used to inspect — must have ZERO effect!
  let InitSet = { 999, 888, 777 }
  let Y = { 999 }
  let r = 999

  for curve in [Ristretto255, P256, Curve.P384]:
    let enc = ElGamal.ThresholdExp(curve, 2-of-2)
    let (pk, sk_s, sk_l) = enc.keygen()

    // Batch encryption of indicator vector [1, 0, 1, 1, 0]
    let (batch_ct, wit) = enc.encrypt_batch(pk, [1, 0, 1, 1, 0])
    assert(batch_ct.size == 5)
    assert(len(batch_ct.ciphertexts) == 5)

    // Homomorphic inner product with explicit weight vector [1, 1, 0, 1, 1] -> sum = 2
    let ip_ct = enc.rerand_mul(pk, batch_ct, [1, 1, 0, 1, 1])
    let acc0 = enc.hom_add(enc.zero(), ip_ct)

    // Homomorphic scalar multiplication + addition: 2 + 4 * 3 = 14
    let (ct3, _) = enc.encrypt(pk, 3)
    let scaled = enc.rerand_mul(pk, ct3, 4)
    let acc = enc.hom_add(acc0, scaled)

    // Partial decryption with Chaum-Pedersen DLEQ proof
    let (d_r, pi_s) = enc.partial_dec_with_proof(sk_s, acc, "std06/dleq")
    assert(enc.verify_partial_dec(d_r, pi_s, "std06/dleq"))
    assert(!enc.verify_partial_dec(d_r, pi_s, "std06/wrong-tag"))

    // Combine with second share + BSGS discrete log recovery
    let recovered = enc.combine_dlog_small(sk_l, d_r, 64)
    assert(recovered == 14)

  // Larger BSGS discrete log recovery (m = 1337 with m_max = 2000)
  let enc_big = ElGamal.ThresholdExp(Ristretto255, 2-of-2)
  let (pk_b, sk_s_b, sk_l_b) = enc_big.keygen()
  let (ct_big, _) = enc_big.encrypt(pk_b, 1337)
  let (d_big, pi_big) = enc_big.partial_dec_with_proof(sk_s_b, ct_big)
  assert(enc_big.verify_partial_dec(d_big, pi_big))
  assert(enc_big.combine_dlog_small(sk_l_b, d_big, 2000) == 1337)
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).unwrap();
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].passed, "{:?}", outcomes[0].error);

    // Out-of-bound discrete log must return Err cleanly
    let err = eval_err(
        r#"
let enc = ElGamal.ThresholdExp(Ristretto255, 2-of-2)
let (pk, sk_s, sk_l) = enc.keygen()
let (ct, _) = enc.encrypt(pk, 50)
let (d_r, _) = enc.partial_dec_with_proof(sk_s, ct)
enc.combine_dlog_small(sk_l, d_r, 10)
"#,
    );
    assert!(err.contains("discrete log not found"));
}

// ============================================================================
// STD-07: Reject Modulus `<= 0` Cleanly Without Panicking
// ============================================================================

#[test]
fn std07_modulus_zero_and_negative_rejected_without_panic() {
    let cases = [
        "poly_eval([1, 2], 3, 0)",
        "poly_eval([1, 2], 3, -7)",
        "det([[1, 2], [3, 4]], 0)",
        "det([[1, 2], [3, 4]], -7)",
        "rref([[1, 2], [3, 4]], 0)",
        "rref([[1, 2], [3, 4]], -7)",
        "inv([[1, 2], [3, 4]], 0)",
        "inv([[1, 2], [3, 4]], -7)",
        "mat_mul([[1, 2]], [[3], [4]], 0)",
        "mat_mul([[1, 2]], [[3], [4]], -7)",
        "lagrange_interp([(0, 1), (1, 2)], 5, 0)",
        "lagrange_interp([(0, 1), (1, 2)], 5, -7)",
    ];
    for expr in cases {
        let err = eval_err(expr);
        assert!(
            err.contains("modulus must be positive"),
            "case `{expr}` returned unexpected error: {err}"
        );
    }
}

// ============================================================================
// STD-13: Secure RSA Defaults & Minimum Key Size
// ============================================================================

#[test]
fn std13_rsa_secure_defaults_and_minimum_key_size() {
    // Positional/default weak key sizes MUST fail closed
    for weak in [
        "RSA_OAEP.keygen(512)",
        "RSA_PSS.keygen(512)",
        "RSA_OAEP.keygen(1024)",
        "RSA_PSS.keygen(1536)",
        "RSA_OAEP.keygen(4097)",
    ] {
        let err = eval_err(weak);
        assert!(
            err.contains("RSA modulus size"),
            "weak call `{weak}` returned unexpected error: {err}"
        );
    }

    let err512 = eval_err("RSA_OAEP.keygen(512)");
    assert!(
        err512.contains("2048") && err512.contains("allow_insecure_bits=true"),
        "512-bit error should guide user clearly: {err512}"
    );

    // Even with allow_insecure_bits=true, < 512 bits is rejected
    assert!(eval_err("RSA_OAEP.keygen(256, allow_insecure_bits = true)").contains("512"));

    // Default keygen produces >= 2048 bits and round-trips OAEP
    let src = r#"
let (pk, sk) = RSA_OAEP.keygen()
assert(pk.bits >= 2048)
assert(pk.bits == 2048)
let ct = RSA_OAEP.encrypt(pk, "std13-secure-default")
assert(RSA_OAEP.decrypt(sk, ct) == Utf8("std13-secure-default"))

// Explicit opt-in works for small toy demos
let (tpk, tsk) = RSA_PSS.keygen(512, allow_insecure_bits = true)
assert(tpk.bits == 512)
let sig = RSA_PSS.sign(tsk, "toy", 16)
assert(RSA_PSS.verify(tpk, "toy", sig, 16))
true
"#;
    assert_eq!(eval_ok(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// STD-20: RFC 9380 `BLS12_381.hash_to_g1`
// ============================================================================

#[test]
fn std20_bls12_381_rfc9380_hash_to_g1() {
    // Official RFC 9380 Appendix J.9.1 test vectors for BLS12381G1_XMD:SHA-256_SSWU_RO_
    // DST = "QUUX-V01-CS02-with-BLS12381G1_XMD:SHA-256_SSWU_RO_"
    let rfc_dst = b"QUUX-V01-CS02-with-BLS12381G1_XMD:SHA-256_SSWU_RO_";
    let vectors: &[(&[u8], &str, &str)] = &[
        (
            b"",
            "052926add2207b76ca4fa57a8734416c8dc95e24501772c814278700eed6d1e4e8cf62d9c09db0fac349612b759e79a1",
            "08ba738453bfed09cb546dbb0783dbb3a5f1f566ed67bb6be0e8c67e2e81a4cc68ee29813bb7994998f3eae0c9c6a265",
        ),
        (
            b"abc",
            "03567bc5ef9c690c2ab2ecdf6a96ef1c139cc0b2f284dca0a9a7943388a49a3aee664ba5379a7655d3c68900be2f6903",
            "0b9c15f3fe6e5cf4211f346271d7b01c8f3b28be689c8429c85b67af215533311f0b8dfaaa154fa6b88176c229f2885d",
        ),
    ];

    let hex_to_fq = |h: &str| -> Fq {
        let bs: Vec<u8> = (0..h.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
            .collect();
        Fq::from_be_bytes_mod_order(&bs)
    };

    for &(msg, exp_x_hex, exp_y_hex) in vectors {
        let pt = bls_hash_to_g1_affine_with_dst(msg, rfc_dst).unwrap();
        assert!(pt.is_on_curve());
        assert!(pt.is_in_correct_subgroup_assuming_on_curve());
        let (x, y) = pt.xy().expect("RFC 9380 vector must be non-identity");
        assert_eq!(x, hex_to_fq(exp_x_hex), "RFC 9380 x mismatch for msg={msg:?}");
        assert_eq!(y, hex_to_fq(exp_y_hex), "RFC 9380 y mismatch for msg={msg:?}");
    }

    // Verify ProofOven builtin matches RFC 9380 vector and default BLS_SIG DST
    let src = r#"
test "STD-20: BLS12_381.hash_to_g1 RFC 9380 compliance":
  let r = BLS12_381.order()
  let h1 = BLS12_381.hash_to_g1("hello RFC 9380")
  let h1_again = BLS12_381.hash_to_g1("hello RFC 9380")
  let h1_explicit = BLS12_381.hash_to_g1("hello RFC 9380", "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_")
  let h2 = BLS12_381.hash_to_g1("different message")

  assert(h1 == h1_again)
  assert(h1 == h1_explicit)
  assert(h1 != h2)
  assert(h1 != BLS12_381.identity_g1())
  assert(BLS12_381.is_on_curve(h1))
  // Prime-order-r subgroup check: r * H(m) == O_G1
  assert(BLS12_381.scalar_mul_g1(h1, r) == BLS12_381.identity_g1())

  // BLS signature round-trip using RFC 9380 hash_to_g1
  let sk = 9988776655
  let pk = BLS12_381.scalar_mul_g2(BLS12_381.g2(), sk)
  let sig = BLS12_381.sign(sk, "hello RFC 9380")
  assert(BLS12_381.verify(pk, "hello RFC 9380", sig))
  assert(!BLS12_381.verify(pk, "tampered", sig))
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).unwrap();
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].passed, "{:?}", outcomes[0].error);

    // Cross-check Eval builtin output for RFC 9380 vector msg="abc" with custom DST
    let val = eval_ok(
        r#"BLS12_381.hash_to_g1("abc", "QUUX-V01-CS02-with-BLS12381G1_XMD:SHA-256_SSWU_RO_")"#,
        EvalOptions::default(),
    );
    let Value::Map(m) = val else {
        panic!("expected ECPoint map");
    };
    let compressed = m.get("bytes").unwrap().as_bytes().unwrap();
    let decoded = G1Affine::deserialize_compressed(compressed.as_slice()).unwrap();
    let expected = bls_hash_to_g1_affine_with_dst(b"abc", rfc_dst).unwrap();
    assert_eq!(decoded, expected);

    // Default DST constant check
    assert_eq!(
        BLS_SIG_G1_RFC9380_DST,
        b"BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_"
    );
}

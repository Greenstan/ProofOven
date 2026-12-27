use proofoven_eval::{roast_file, EvalOptions, EvalSession, Value};
use proofoven_syntax::parse;
use rand::RngCore;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn hex_decode(s: &str) -> Vec<u8> {
    let cleaned: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(cleaned.len() % 2, 0);
    (0..cleaned.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&cleaned[i..i + 2], 16).unwrap())
        .collect()
}

fn eval_bytes(src: &str, opts: EvalOptions) -> Vec<u8> {
    let ast = parse_ok(src);
    let rep = roast_file(&ast, opts).unwrap_or_else(|e| panic!("eval failed: {e}"));
    match rep.last_value {
        Value::Bytes(b) => b,
        other => panic!("expected Value::Bytes, got {other:?}"),
    }
}

#[test]
fn test_chacha20_rfc8439_section_2_4_2() {
    let src = r#"
let key = std.text.Hex.decode("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
let nonce = std.text.Hex.decode("000000000000004a00000000")
let pt = "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
let ct = std.crypto.ChaCha20.encrypt(key, nonce, 1, pt)
let dec = std.crypto.ChaCha20.decrypt(key, nonce, 1, ct)
assert(dec == std.text.Utf8.encode(pt))
ct
"#;
    let ct = eval_bytes(src, EvalOptions::default());
    let expected = hex_decode(
        "6e2e359a2568f98041ba0728dd0d6981\
         e97e7aec1d4360c20a27afccfd9fae0b\
         f91b65c5524733ab8f593dabcd62b357\
         1639d624e65152ab8f530c359f0861d8\
         07ca0dbf500d6a6156a38e088a22b65e\
         52bc514d16ccf806818ce91ab7793736\
         5af90bbf74a35be6b40b8eedf2785e42\
         874d",
    );
    assert_eq!(ct, expected, "RFC 8439 §2.4.2 ChaCha20 ciphertext mismatch");
}

#[test]
fn test_sha3_256_fips202_vectors() {
    let empty_digest = eval_bytes(r#"std.crypto.SHA3_256("")"#, EvalOptions::default());
    assert_eq!(
        empty_digest,
        hex_decode("a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
        "FIPS 202 SHA3-256(\"\") mismatch"
    );

    let abc_digest = eval_bytes(r#"std.crypto.SHA3_256("abc")"#, EvalOptions::default());
    assert_eq!(
        abc_digest,
        hex_decode("3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"),
        "FIPS 202 SHA3-256(\"abc\") mismatch"
    );
}

#[test]
fn test_hmac_sha256_rfc4231_cases_1_and_2() {
    // RFC 4231 Test Case 1: Key = 0x0b * 20, Data = "Hi There"
    let case1 = eval_bytes(
        r#"
let key = std.text.Hex.decode("0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b")
std.crypto.HMAC_SHA256(key, "Hi There")
"#,
        EvalOptions::default(),
    );
    assert_eq!(
        case1,
        hex_decode("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
        "RFC 4231 Case 1 mismatch"
    );

    // RFC 4231 Test Case 2: Key = "Jefe", Data = "what do ya want for nothing?"
    let case2 = eval_bytes(
        r#"std.crypto.HMAC_SHA256("Jefe", "what do ya want for nothing?")"#,
        EvalOptions::default(),
    );
    assert_eq!(
        case2,
        hex_decode("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
        "RFC 4231 Case 2 mismatch"
    );
}

#[test]
fn test_blake3_standard_vectors() {
    let empty_digest = eval_bytes(r#"std.crypto.BLAKE3("")"#, EvalOptions::default());
    assert_eq!(
        empty_digest,
        hex_decode("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
        "BLAKE3(\"\") mismatch"
    );

    let abc_digest = eval_bytes(r#"std.crypto.BLAKE3("abc")"#, EvalOptions::default());
    assert_eq!(
        abc_digest,
        hex_decode("6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"),
        "BLAKE3(\"abc\") mismatch"
    );
}

#[test]
fn test_mlkem_512_768_1024_roundtrip_and_tamper_rejection() {
    for (level, exp_pk, exp_sk, exp_ct) in [
        (512, 800usize, 1632usize, 768usize),
        (768, 1184usize, 2400usize, 1088usize),
        (1024, 1568usize, 3168usize, 1568usize),
    ] {
        let src = format!(
            r#"
let kp = std.crypto.MLKEM.keygen({level})
let pk = kp[0]
let sk = kp[1]
let enc = std.crypto.MLKEM.encaps(pk)
let ct = enc[0]
let ss_enc = enc[1]
let ss_dec = std.crypto.MLKEM.decaps(sk, ct)
assert(ss_enc == ss_dec)
(pk, sk, ct, ss_enc, ss_dec)
"#
        );
        let ast = parse_ok(&src);
        let rep = roast_file(&ast, EvalOptions::default())
            .unwrap_or_else(|e| panic!("ML-KEM-{level} eval failed: {e}"));
        let tuple = match rep.last_value {
            Value::Tuple(t) => t,
            other => panic!("expected tuple, got {other:?}"),
        };
        let pk = tuple[0].as_bytes().unwrap();
        let sk = tuple[1].as_bytes().unwrap();
        let ct = tuple[2].as_bytes().unwrap();
        let ss_enc = tuple[3].as_bytes().unwrap();
        let ss_dec = tuple[4].as_bytes().unwrap();

        assert_eq!(pk.len(), exp_pk, "ML-KEM-{level} pk len");
        assert_eq!(sk.len(), exp_sk, "ML-KEM-{level} sk len");
        assert_eq!(ct.len(), exp_ct, "ML-KEM-{level} ct len");
        assert_eq!(ss_enc.len(), 32);
        assert_eq!(ss_enc, ss_dec);

        // Tamper 1 bit of ciphertext -> implicit rejection must return a different 32-byte key!
        let mut tampered_ct = ct.clone();
        tampered_ct[0] ^= 0x01;
        let ss_tampered = proofoven_eval::stdlib::crypto::mlkem_decaps(&sk, &tampered_ct)
            .expect("decaps should implicitly reject without error");
        assert_eq!(ss_tampered.len(), 32);
        assert_ne!(
            ss_tampered, ss_enc,
            "ML-KEM-{level} tampered ciphertext must not match original shared secret"
        );
    }
}

#[test]
fn test_os_entropy_seeding_produces_distinct_draws() {
    // Default options stay 100% deterministic
    let mut s_det1 = EvalSession::new(EvalOptions::default());
    let mut s_det2 = EvalSession::new(EvalOptions::default());
    let mut d1 = [0u8; 32];
    let mut d2 = [0u8; 32];
    s_det1.rng.fill_bytes(&mut d1);
    s_det2.rng.fill_bytes(&mut d2);
    assert_eq!(d1, d2, "default EvalOptions must remain deterministic");

    // OS-entropy options produce distinct 256-bit draws across runs
    let opts1 = EvalOptions::default().with_os_entropy();
    let opts2 = EvalOptions::default().with_os_entropy();
    assert!(opts1.seed_bytes.is_some());
    assert!(opts2.seed_bytes.is_some());
    assert_ne!(
        opts1.seed_bytes, opts2.seed_bytes,
        "OS entropy seeds should be distinct"
    );

    let mut s_os1 = EvalSession::new(opts1);
    let mut s_os2 = EvalSession::new(opts2);
    let mut o1 = [0u8; 32];
    let mut o2 = [0u8; 32];
    s_os1.rng.fill_bytes(&mut o1);
    s_os2.rng.fill_bytes(&mut o2);
    assert_ne!(o1, o2, "OS-seeded CSPRNG draws should be distinct");
}

#[test]
fn test_fips202_sha3_512_and_shake_kats() {
    use proofoven_eval::stdlib::crypto::{sha3_512_bytes, shake128_xof, shake256_xof};

    // Official NIST FIPS 202 KAT: SHA3-512("")
    assert_eq!(
        sha3_512_bytes(b"").as_slice(),
        hex_decode(
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
             15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
        )
        .as_slice(),
        "FIPS 202 SHA3-512(\"\") mismatch"
    );

    // Official NIST FIPS 202 KAT: SHA3-512("abc")
    assert_eq!(
        sha3_512_bytes(b"abc").as_slice(),
        hex_decode(
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
             10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
        )
        .as_slice(),
        "FIPS 202 SHA3-512(\"abc\") mismatch"
    );

    // Official NIST FIPS 202 KAT: SHAKE128("", 32)
    assert_eq!(
        shake128_xof(b"", 32),
        hex_decode("7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"),
        "FIPS 202 SHAKE128(\"\", 32) mismatch"
    );

    // Official NIST FIPS 202 KAT: SHAKE256("", 32)
    assert_eq!(
        shake256_xof(b"", 32),
        hex_decode("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"),
        "FIPS 202 SHAKE256(\"\", 32) mismatch"
    );

    // Verify prefix consistency across multi-block XOF squeezes (>168 / >136 bytes)
    let long_128 = shake128_xof(b"", 512);
    assert_eq!(&long_128[..32], &shake128_xof(b"", 32)[..]);
    let long_256 = shake256_xof(b"", 512);
    assert_eq!(&long_256[..32], &shake256_xof(b"", 32)[..]);
}

#[test]
fn test_mlkem_ntt_matches_schoolbook_negacyclic_mul() {
    use proofoven_eval::stdlib::crypto::{mlkem_intt, mlkem_ntt, mlkem_ntt_mul};

    fn schoolbook_negacyclic_mul(a: &[u16; 256], b: &[u16; 256]) -> [u16; 256] {
        let mut acc = [0i64; 256];
        for i in 0..256 {
            for j in 0..256 {
                let prod = (a[i] as i64) * (b[j] as i64);
                if i + j < 256 {
                    acc[i + j] += prod;
                } else {
                    acc[i + j - 256] -= prod;
                }
            }
        }
        let mut out = [0u16; 256];
        for i in 0..256 {
            out[i] = acc[i].rem_euclid(3329) as u16;
        }
        out
    }

    // 1. Edge cases: zero, X^255 * X == -1 == 3328, all-max (3328)
    let zero = [0u16; 256];
    assert_eq!(mlkem_intt(&mlkem_ntt(&zero)), zero);

    let mut x1 = [0u16; 256];
    x1[1] = 1;
    let mut x255 = [0u16; 256];
    x255[255] = 1;
    let prod_neg1 = mlkem_intt(&mlkem_ntt_mul(&mlkem_ntt(&x255), &mlkem_ntt(&x1)));
    assert_eq!(prod_neg1, schoolbook_negacyclic_mul(&x255, &x1));
    assert_eq!(prod_neg1[0], 3328);

    let all_max = [3328u16; 256];
    assert_eq!(mlkem_intt(&mlkem_ntt(&all_max)), all_max);
    assert_eq!(
        mlkem_intt(&mlkem_ntt_mul(&mlkem_ntt(&all_max), &mlkem_ntt(&all_max))),
        schoolbook_negacyclic_mul(&all_max, &all_max)
    );

    // 2. Deterministic pseudorandom polynomials over Z_3329[X]/(X^256 + 1)
    let mut state = 0x51a7_c0de_f1b2_9834u64;
    let mut next_coeff = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % 3329) as u16
    };
    for _ in 0..16 {
        let mut a = [0u16; 256];
        let mut b = [0u16; 256];
        for i in 0..256 {
            a[i] = next_coeff();
            b[i] = next_coeff();
        }
        assert_eq!(mlkem_intt(&mlkem_ntt(&a)), a, "INTT(NTT(a)) != a");
        let ntt_prod = mlkem_intt(&mlkem_ntt_mul(&mlkem_ntt(&a), &mlkem_ntt(&b)));
        let sb_prod = schoolbook_negacyclic_mul(&a, &b);
        assert_eq!(ntt_prod, sb_prod, "FIPS 203 NTT mul diverged from schoolbook");
    }
}

#[test]
fn test_mlkem_fips203_deterministic_malformed_ek_and_implicit_rejection() {
    use proofoven_eval::stdlib::crypto::{
        mlkem_decaps, mlkem_encaps_deterministic, mlkem_keygen_deterministic, shake256_xof,
    };

    let d = [0x42u8; 32];
    let z = [0x99u8; 32];
    let m = [0x17u8; 32];

    for (level, exp_ek, exp_dk, exp_ct) in [
        (512i128, 800usize, 1632usize, 768usize),
        (768, 1184, 2400, 1088),
        (1024, 1568, 3168, 1568),
    ] {
        // Deterministic KeyGen + Encaps + Decaps round-trip
        let (ek1, dk1) = mlkem_keygen_deterministic(level, &d, &z).expect("keygen 1");
        let (ek2, dk2) = mlkem_keygen_deterministic(level, &d, &z).expect("keygen 2");
        assert_eq!(ek1, ek2, "ML-KEM-{level} keygen must be deterministic");
        assert_eq!(dk1, dk2, "ML-KEM-{level} keygen must be deterministic");
        assert_eq!(ek1.len(), exp_ek);
        assert_eq!(dk1.len(), exp_dk);

        let (ct1, ss_enc1) = mlkem_encaps_deterministic(&ek1, &m).expect("encaps 1");
        let (ct2, ss_enc2) = mlkem_encaps_deterministic(&ek1, &m).expect("encaps 2");
        assert_eq!(ct1, ct2, "ML-KEM-{level} encaps must be deterministic");
        assert_eq!(ss_enc1, ss_enc2);
        assert_eq!(ct1.len(), exp_ct);
        assert_eq!(ss_enc1.len(), 32);

        let ss_dec = mlkem_decaps(&dk1, &ct1).expect("decaps valid ct");
        assert_eq!(ss_dec, ss_enc1, "ML-KEM-{level} shared secret mismatch");

        // Mandatory FIPS 203 §7.2 encapsulation-key modulus validation:
        // Inject 12-bit coefficient 3329 (0x0D01) into first 2 bytes of ek -> must return Err!
        let mut bad_ek_3329 = ek1.clone();
        bad_ek_3329[0] = 0x01;
        bad_ek_3329[1] = (bad_ek_3329[1] & 0xf0) | 0x0d; // d0 = 0x0d01 = 3329
        let err_3329 = mlkem_encaps_deterministic(&bad_ek_3329, &m)
            .expect_err("ML-KEM encaps must reject ek with coefficient == 3329");
        assert!(
            err_3329.contains("3329") || err_3329.contains("malformed"),
            "unexpected error for malformed ek (3329): {err_3329}"
        );

        // Inject 12-bit coefficient 4095 (0x0FFF) at the last polynomial byte pair -> must return Err!
        let mut bad_ek_4095 = ek1.clone();
        let last_poly_end = exp_ek - 32;
        bad_ek_4095[last_poly_end - 2] |= 0xf0;
        bad_ek_4095[last_poly_end - 1] = 0xff; // d1 = 0x0fff = 4095
        assert!(
            mlkem_encaps_deterministic(&bad_ek_4095, &m).is_err(),
            "ML-KEM-{level} encaps must reject ek with coefficient == 4095"
        );

        // Tampered ciphertext: FIPS 203 constant-time implicit rejection MUST equal J(z || ct_bad) = SHAKE256(z || ct_bad, 32)
        let mut tampered_ct = ct1.clone();
        tampered_ct[ct1.len() / 2] ^= 0x80;
        let ss_rej = mlkem_decaps(&dk1, &tampered_ct).expect("decaps tampered ct");
        let mut j_in = Vec::with_capacity(32 + tampered_ct.len());
        j_in.extend_from_slice(&z);
        j_in.extend_from_slice(&tampered_ct);
        let expected_k_bar = shake256_xof(&j_in, 32);
        assert_eq!(
            ss_rej, expected_k_bar,
            "ML-KEM-{level} implicit rejection key must equal FIPS 203 SHAKE256(z || ct', 32)"
        );
        assert_ne!(ss_rej, ss_enc1);
    }
}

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

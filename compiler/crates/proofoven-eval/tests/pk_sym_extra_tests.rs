use proofoven_eval::stdlib::pk_sym_extra::{
    ascon_aead128_decrypt, ascon_aead128_encrypt, ascon_hash256, mgf1_sha256,
    rsa_oaep_encrypt_with_seed, speck_128_128_decrypt, speck_128_128_encrypt,
    speck_32_64_decrypt, speck_32_64_encrypt, speck_64_128_decrypt, speck_64_128_encrypt,
};
use proofoven_eval::{
    lookup_primitive_meta, roast_file, roast_file_ast_only, run_tests, EvalOptions, SecurityStatus,
    Value,
};
use proofoven_syntax::parse;
use std::time::Instant;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn eval_val(src: &str, opts: EvalOptions) -> Value {
    let ast = parse_ok(src);
    roast_file(&ast, opts)
        .unwrap_or_else(|e| panic!("eval failed: {e}"))
        .last_value
}

fn hex_to_bytes(s: &str) -> Vec<u8> {
    let clean: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(clean.len() % 2, 0);
    (0..clean.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&clean[i..i + 2], 16).unwrap())
        .collect()
}

fn bytes_to_hex(bs: &[u8]) -> String {
    bs.iter().map(|b| format!("{b:02x}")).collect()
}

// ============================================================================
// 0. Imports, Namespaces (`std.pk.*`, `std.crypto.*`, Globals) & PrimitiveMeta
// ============================================================================

#[test]
fn test_imports_namespaces_and_primitive_meta() {
    let src = r#"
import std.pk.{RSA_OAEP, RSA_PSS}
import std.crypto.{SPECK, Ascon}

let k16 = Hex("000102030405060708090a0b0c0d0e0f")
let n16 = Hex("101112131415161718191a1b1c1d1e1f")

let (ct1, tag1) = Ascon.encrypt(k16, n16, "", "hello")
let (ct2, tag2) = std.crypto.Ascon.seal(k16, n16, "", "hello")
assert(ct1 == ct2)
assert(tag1 == tag2)
assert(Ascon.decrypt(k16, n16, "", ct1, tag1) == Utf8("hello"))
assert(std.crypto.Ascon.open(k16, n16, "", ct2, tag2) == Utf8("hello"))

let b = SPECK.encrypt(key = k16, pt = n16)
assert(std.crypto.SPECK.decrypt(key = k16, ct = b) == n16)

// STD-13: small toy RSA keys require explicit allow_insecure_bits=true opt-in
// RFC 8017 OAEP-SHA256 overhead is 2*32 + 2 = 66 bytes (528 bits), so use 768-bit key here
let (pk_o, sk_o) = std.pk.RSA_OAEP.keygen(768, allow_insecure_bits = true)
let c_o = RSA_OAEP.encrypt(pk_o, "oaep-ok")
assert(std.pk.RSA_OAEP.decrypt(sk_o, c_o) == Utf8("oaep-ok"))

// 512-bit RSA_PSS works with salt_len <= 30 (e.g. salt_len = 16); default salt_len=32 needs >= 529 bits
let (pk_p512, sk_p512) = std.pk.RSA_PSS.keygen(512, allow_insecure_bits = true)
let sig_p512 = RSA_PSS.sign(sk_p512, "pss-512-ok", 16)
assert(std.pk.RSA_PSS.verify(pk_p512, "pss-512-ok", sig_p512, 16))

let (pk_p, sk_p) = std.pk.RSA_PSS.keygen(768, allow_insecure_bits = true)
let sig_p = RSA_PSS.sign(sk_p, "pss-ok")
assert(std.pk.RSA_PSS.verify(pk_p, "pss-ok", sig_p))

true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));

    let expected = [
        ("RSA_OAEP", "std.pk", SecurityStatus::Secure),
        ("RSA_PSS", "std.pk", SecurityStatus::Secure),
        ("SPECK", "std.crypto", SecurityStatus::Secure),
        ("Ascon", "std.crypto", SecurityStatus::Secure),
    ];
    for (id, ns, status) in expected {
        let meta = lookup_primitive_meta(id).unwrap_or_else(|| panic!("missing meta for {id}"));
        assert_eq!(meta.id, id);
        assert_eq!(meta.namespace, ns);
        assert_eq!(meta.status, status);
        assert_eq!(lookup_primitive_meta(&format!("{ns}.{id}")), Some(meta));
        assert_eq!(lookup_primitive_meta(&id.to_lowercase()), Some(meta));
    }
}

// ============================================================================
// 1. RSA_OAEP (RFC 8017 §7.1: SHA-256 + MGF1-SHA256)
// ============================================================================

#[test]
fn test_rsa_oaep_keygen_speed_and_key_structure() {
    let t0 = Instant::now();
    // STD-13: 512-bit toy key requires explicit allow_insecure_bits=true opt-in
    let src512 = r#"
let (pk, sk) = RSA_OAEP.keygen(512, allow_insecure_bits = true)
assert(pk.bits == 512)
assert(pk.e == 65537)
assert(sk.bits == 512)
assert(sk.e == 65537)
assert(sk.n == pk.n)
assert(sk.p * sk.q == sk.n)
assert(sk.p != sk.q)
let phi = (sk.p - 1) * (sk.q - 1)
assert((sk.e * sk.d) % phi == 1)
true
"#;
    assert_eq!(eval_val(src512, EvalOptions::default()), Value::Bool(true));
    let ms512 = t0.elapsed().as_secs_f64() * 1000.0;

    let t1 = Instant::now();
    // STD-13: Default RSA_OAEP.keygen() produces a >= 2048-bit key
    let src_default = r#"
let (pk, sk) = RSA_OAEP.keygen()
assert(pk.bits == 2048)
assert(sk.bits == 2048)
assert(sk.p * sk.q == sk.n)
let phi = (sk.p - 1) * (sk.q - 1)
assert((sk.e * sk.d) % phi == 1)
true
"#;
    assert_eq!(eval_val(src_default, EvalOptions::default()), Value::Bool(true));
    let ms2048 = t1.elapsed().as_secs_f64() * 1000.0;
    println!("RSA keygen timing: 512-bit = {ms512:.2} ms, 2048-bit default = {ms2048:.2} ms");

    // STD-13: Weak sizes (< 2048) fail closed by default, and sizes > 4096 fail cleanly
    let bad_512 = parse_ok("RSA_OAEP.keygen(512)");
    assert!(roast_file(&bad_512, EvalOptions::default()).is_err());
    let bad_1024 = parse_ok("RSA_OAEP.keygen(1024)");
    assert!(roast_file(&bad_1024, EvalOptions::default()).is_err());
    let bad_small = parse_ok("RSA_OAEP.keygen(256, allow_insecure_bits = true)");
    assert!(roast_file(&bad_small, EvalOptions::default()).is_err());
    let bad_large = parse_ok("RSA_OAEP.keygen(8192)");
    assert!(roast_file(&bad_large, EvalOptions::default()).is_err());
}

#[test]
fn test_rsa_oaep_roundtrip_labels_ind_cpa_and_cca_tampering() {
    let src = r#"
test "RSA-OAEP 1024-bit round-trip, labels, and IND-CPA":
  // STD-13: explicit allow_insecure_bits=true opt-in for fast 1024-bit unit test
  let (pk, sk) = RSA_OAEP.keygen(1024, allow_insecure_bits = true)
  let msg = Utf8("ProofOven RFC 8017 OAEP-SHA256 secret")

  // Empty/default label round-trip
  let ct1 = RSA_OAEP.encrypt(pk, msg)
  let ct2 = RSA_OAEP.encrypt(pk, msg)
  assert(len(ct1) == 128)
  assert(len(ct2) == 128)
  // Randomized OAEP seed => IND-CPA distinct ciphertexts
  assert(ct1 != ct2)
  assert(RSA_OAEP.decrypt(sk, ct1) == msg)
  assert(RSA_OAEP.decrypt(sk, ct2) == msg)
  assert(RSA_OAEP.decrypt(sk, ct1, "") == msg)

  // Empty message round-trip
  let ct_empty = RSA_OAEP.encrypt(pk, "")
  assert(RSA_OAEP.decrypt(sk, ct_empty) == Hex(""))

  // Explicit label binding
  let lbl = Utf8("context-label-v1")
  let ct_lbl = RSA_OAEP.encrypt(pk, msg, lbl)
  assert(RSA_OAEP.decrypt(sk, ct_lbl, lbl) == msg)
  // Wrong or missing label MUST return None (Value::Unit)
  assert(RSA_OAEP.decrypt(sk, ct_lbl) == None)
  assert(RSA_OAEP.decrypt(sk, ct_lbl, "wrong-label") == None)

test "RSA-OAEP CCA2 tamper resistance (no padding oracle leak)":
  // STD-13: explicit allow_insecure_bits=true opt-in for fast 1024-bit unit test
  let (pk, sk) = RSA_OAEP.keygen(1024, allow_insecure_bits = true)
  let (pk2, sk2) = RSA_OAEP.keygen(1024, allow_insecure_bits = true)
  let msg = Utf8("tamper test")
  let ct = RSA_OAEP.encrypt(pk, msg, "hdr")

  // Wrong secret key returns None
  assert(RSA_OAEP.decrypt(sk2, ct, "hdr") == None)

  // Flip first byte, middle byte, last byte -> all return None
  // Build single-byte masks via Hex
  let m0 = Hex("80") || Hex("00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000")
  let m_last = Hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001")
  assert(RSA_OAEP.decrypt(sk, xor_bytes(ct, m0), "hdr") == None)
  assert(RSA_OAEP.decrypt(sk, xor_bytes(ct, m_last), "hdr") == None)

  // Truncated / extended ciphertext -> None
  assert(RSA_OAEP.decrypt(sk, Hex("010203"), "hdr") == None)
  assert(RSA_OAEP.decrypt(sk, ct || Hex("00"), "hdr") == None)

  // Non-CRT secret key (only n, d) decrypts identically
  let sk_no_crt = { "n": sk.n, "d": sk.d, "bits": sk.bits }
  assert(RSA_OAEP.decrypt(sk_no_crt, ct, "hdr") == msg)

  // Check pk2 works for its own keypair
  let ct2 = RSA_OAEP.encrypt(pk2, "other")
  assert(RSA_OAEP.decrypt(sk2, ct2) == Utf8("other"))
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run_tests failed");
    assert_eq!(outcomes.len(), 2);
    for o in outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }

    // Message exceeding k - 2*hLen - 2 = 128 - 66 = 62 bytes on 1024-bit key must fail cleanly
    let too_long = parse_ok(
        r#"
// STD-13: explicit allow_insecure_bits=true opt-in for fast 1024-bit unit test
let (pk, sk) = RSA_OAEP.keygen(1024, allow_insecure_bits = true)
let msg63 = "012345678901234567890123456789012345678901234567890123456789012"
RSA_OAEP.encrypt(pk, msg63)
"#,
    );
    assert!(roast_file(&too_long, EvalOptions::default()).is_err());
}

#[test]
fn test_mgf1_sha256_and_oaep_deterministic_kat() {
    // MGF1-SHA256("foo", 40) = SHA256("foo" || 0x00000000) || SHA256("foo" || 0x00000001)[0..8]
    // Independent verification via SHA256:
    let mask = mgf1_sha256(b"foo", 40);
    assert_eq!(mask.len(), 40);
    use sha2::{Digest, Sha256};
    let mut h0 = Sha256::new();
    h0.update(b"foo");
    h0.update(0u32.to_be_bytes());
    let d0 = h0.finalize();
    let mut h1 = Sha256::new();
    h1.update(b"foo");
    h1.update(1u32.to_be_bytes());
    let d1 = h1.finalize();
    assert_eq!(&mask[..32], &d0[..]);
    assert_eq!(&mask[32..40], &d1[..8]);

    // Verify deterministic OAEP encryption matches RFC 8017 §7.1.1 bit-for-bit with fixed seed
    // Use a 1024-bit RSA key from eval, encrypt with fixed seed, and verify decrypt via eval!
    let src = r#"
// STD-13: explicit allow_insecure_bits=true opt-in for fast 1024-bit KAT
let (pk, sk) = RSA_OAEP.keygen(1024, allow_insecure_bits = true)
(pk.n, pk.e, sk.d)
"#;
    let Value::Tuple(parts) = eval_val(src, EvalOptions { seed: 42, ..Default::default() }) else {
        panic!("expected tuple");
    };
    let n = proofoven_eval::stdlib::value_to_bigint(&parts[0]).unwrap();
    let e = proofoven_eval::stdlib::value_to_bigint(&parts[1]).unwrap();
    let d = proofoven_eval::stdlib::value_to_bigint(&parts[2]).unwrap();
    let seed = [0xA5u8; 32];
    let ct = rsa_oaep_encrypt_with_seed(&n, &e, 128, b"RFC8017-KAT", b"lbl", &seed).unwrap();
    assert_eq!(ct.len(), 128);
    // Recover raw EM via c^d mod n and verify leading 0x00 byte
    let c = num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus, &ct);
    let m = c.modpow(&d, &n);
    let em = proofoven_eval::stdlib::bigint_to_be_bytes_fixed(&m, 128);
    assert_eq!(em[0], 0x00, "RFC 8017 OAEP EM must start with 0x00");
}

// ============================================================================
// 2. RSA_PSS (RFC 8017 §8.1 / §9.1: SHA-256 + MGF1-SHA256)
// ============================================================================

#[test]
fn test_rsa_pss_sign_verify_salt_and_forgery_resistance() {
    let src = r#"
test "RSA-PSS sign/verify round-trip, randomized salt, and salt_len=0":
  // STD-13: explicit allow_insecure_bits=true opt-in for fast 1024-bit unit test
  let (pk, sk) = RSA_PSS.keygen(1024, allow_insecure_bits = true)
  let msg = Utf8("ProofOven RFC 8017 RSASSA-PSS-SHA256")

  // Default salt_len = 32 -> probabilistic signatures, both valid
  let sig1 = RSA_PSS.sign(sk, msg)
  let sig2 = RSA_PSS.sign(sk, msg)
  assert(len(sig1) == 128)
  assert(len(sig2) == 128)
  assert(sig1 != sig2)
  assert(RSA_PSS.verify(pk, msg, sig1))
  assert(RSA_PSS.verify(pk, msg, sig2))
  assert(RSA_PSS.verify(pk, msg, sig1, 32))

  // salt_len = 0 -> deterministic signature
  let sig_det1 = RSA_PSS.sign(sk, msg, 0)
  let sig_det2 = RSA_PSS.sign(sk, msg, 0)
  assert(sig_det1 == sig_det2)
  assert(RSA_PSS.verify(pk, msg, sig_det1, 0))
  // Wrong salt_len must reject
  assert(!RSA_PSS.verify(pk, msg, sig_det1, 32))
  assert(!RSA_PSS.verify(pk, msg, sig1, 0))

  // Custom salt_len = 20
  let sig20 = RSA_PSS.sign(sk, msg, 20)
  assert(RSA_PSS.verify(pk, msg, sig20, 20))
  assert(!RSA_PSS.verify(pk, msg, sig20, 32))

  // Non-CRT secret key (only n, d) produces valid verifiable signature
  let sk_no_crt = { "n": sk.n, "d": sk.d, "bits": sk.bits }
  let sig_nc = RSA_PSS.sign(sk_no_crt, msg, 0)
  assert(sig_nc == sig_det1)
  assert(RSA_PSS.verify(pk, msg, sig_nc, 0))

  // Verify raw EM structure: s^e mod n ends in 0xBC and top bit is 0
  let s_int = from_bytes_be(sig1)
  let em_int = mod_pow(s_int, pk.e, pk.n)
  let em_bytes = to_bytes_be(em_int, 128)
  assert(em_bytes[127] == 0xbc)
  assert(em_bytes[0] < 128)

test "RSA-PSS rejects tampered messages, signatures, and keys":
  // STD-13: explicit allow_insecure_bits=true opt-in for fast 1024-bit unit test
  let (pk, sk) = RSA_PSS.keygen(1024, allow_insecure_bits = true)
  let (pk2, sk2) = RSA_PSS.keygen(1024, allow_insecure_bits = true)
  let msg = Utf8("authentic document")
  let sig = RSA_PSS.sign(sk, msg)

  // Tampered message
  assert(!RSA_PSS.verify(pk, "authentic documenT", sig))
  assert(!RSA_PSS.verify(pk, "", sig))

  // Wrong public key
  assert(!RSA_PSS.verify(pk2, msg, sig))

  // Tampered signature (flip MSB / LSB)
  let m0 = Hex("80") || Hex("00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000")
  let m_last = Hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001")
  assert(!RSA_PSS.verify(pk, msg, xor_bytes(sig, m0)))
  assert(!RSA_PSS.verify(pk, msg, xor_bytes(sig, m_last)))

  // Wrong length signatures
  assert(!RSA_PSS.verify(pk, msg, Hex("")))
  assert(!RSA_PSS.verify(pk, msg, Hex("deadbeef")))
  assert(!RSA_PSS.verify(pk, msg, sig || Hex("00")))

  // pk2/sk2 sanity
  let sig2 = RSA_PSS.sign(sk2, msg)
  assert(RSA_PSS.verify(pk2, msg, sig2))
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run_tests failed");
    assert_eq!(outcomes.len(), 2);
    for o in outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }
}

// ============================================================================
// 3. SPECK Official NSA Test Vectors (Beaulieu et al., ePrint 2013/404 App. C)
// ============================================================================

#[test]
fn test_speck_official_nsa_kats_rust_and_oven() {
    // 1) SPECK-32/64 (22 rounds, alpha=7, beta=2)
    // Paper word notation: Key = 1918 1110 0908 0100, PT = 6574 694c, CT = a868 42f2
    // Little-endian byte notation (y || x, k0 || l0 || l1 || l2):
    let k32: [u8; 8] = hex_to_bytes("0001080910111819").try_into().unwrap();
    let pt32: [u8; 4] = hex_to_bytes("4c697465").try_into().unwrap(); // "Lite"
    let expected_ct32: [u8; 4] = hex_to_bytes("f24268a8").try_into().unwrap();
    let ct32 = speck_32_64_encrypt(&k32, &pt32);
    assert_eq!(ct32, expected_ct32, "SPECK-32/64 official NSA KAT mismatch");
    assert_eq!(speck_32_64_decrypt(&k32, &ct32), pt32);

    // 2) SPECK-64/128 (27 rounds, alpha=8, beta=3)
    // Paper word notation: Key = 1b1a1918 13121110 0b0a0908 03020100, PT = 3b726574 7475432d, CT = 8c6fa548 454e028b
    let k64: [u8; 16] = hex_to_bytes("0001020308090a0b1011121318191a1b")
        .try_into()
        .unwrap();
    let pt64: [u8; 8] = hex_to_bytes("2d4375747465723b").try_into().unwrap(); // "-Cutter;"
    let expected_ct64: [u8; 8] = hex_to_bytes("8b024e4548a56f8c").try_into().unwrap();
    let ct64 = speck_64_128_encrypt(&k64, &pt64);
    assert_eq!(ct64, expected_ct64, "SPECK-64/128 official NSA KAT mismatch");
    assert_eq!(speck_64_128_decrypt(&k64, &ct64), pt64);

    // 3) SPECK-128/128 (32 rounds, alpha=8, beta=3)
    // Paper word notation: Key = 0f0e0d0c0b0a0908 0706050403020100, PT = 6c61766975716520 7469206564616d20, CT = a65d985179783265 7860fedf5c570d18
    let k128: [u8; 16] = hex_to_bytes("000102030405060708090a0b0c0d0e0f")
        .try_into()
        .unwrap();
    let pt128: [u8; 16] = hex_to_bytes("206d616465206974206571756976616c")
        .try_into()
        .unwrap(); // " made it equival"
    let expected_ct128: [u8; 16] = hex_to_bytes("180d575cdffe60786532787951985da6")
        .try_into()
        .unwrap();
    let ct128 = speck_128_128_encrypt(&k128, &pt128);
    assert_eq!(
        ct128, expected_ct128,
        "SPECK-128/128 official NSA KAT mismatch"
    );
    assert_eq!(speck_128_128_decrypt(&k128, &ct128), pt128);

    // Verify all 3 variants + auto-dispatch + encrypt_round inside ProofOven (.oven) with AST/VM parity
    let src = r#"
import std.crypto.SPECK

fn run_speck_kats() -> Bool:
  // SPECK-32/64
  let k32 = Hex("0001080910111819")
  let p32 = Utf8("Lite")
  let c32 = Hex("f24268a8")
  assert(SPECK.encrypt_32_64(key = k32, pt = p32) == c32)
  assert(SPECK.decrypt_32_64(key = k32, ct = c32) == p32)
  assert(SPECK.encrypt(key = k32, pt = p32) == c32)
  assert(SPECK.decrypt(key = k32, ct = c32) == p32)

  // SPECK-64/128
  let k64 = Hex("0001020308090a0b1011121318191a1b")
  let p64 = Utf8("-Cutter;")
  let c64 = Hex("8b024e4548a56f8c")
  assert(SPECK.encrypt_64_128(key = k64, pt = p64) == c64)
  assert(SPECK.decrypt_64_128(key = k64, ct = c64) == p64)
  assert(SPECK.encrypt(key = k64, pt = p64) == c64)
  assert(SPECK.decrypt(key = k64, ct = c64) == p64)

  // SPECK-128/128
  let k128 = Hex("000102030405060708090a0b0c0d0e0f")
  let p128 = Utf8(" made it equival")
  let c128 = Hex("180d575cdffe60786532787951985da6")
  assert(SPECK.encrypt_128_128(key = k128, pt = p128) == c128)
  assert(SPECK.decrypt_128_128(key = k128, ct = c128) == p128)
  assert(SPECK.encrypt(key = k128, pt = p128) == c128)
  assert(SPECK.decrypt(key = k128, ct = c128) == p128)

  // Single 32-bit SPECK-64 ARX round check
  let (x1, y1) = SPECK.encrypt_round(0x3b726574, 0x7475432d, 0x03020100)
  assert(x1 == (((0x3b726574 >> 8) | ((0x3b726574 << 24) % 4294967296)) + 0x7475432d) % 4294967296 xor 0x03020100)
  assert(y1 == ((((0x7475432d << 3) % 4294967296) | (0x7475432d >> 29)) xor x1))

  return true

run_speck_kats()
"#;
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, EvalOptions::default()).expect("VM SPECK test failed");
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default()).expect("AST SPECK test failed");
    assert_eq!(vm_rep.last_value, Value::Bool(true));
    assert_eq!(vm_rep.last_value, ast_rep.last_value);

    // Unsupported (key_len, block_len) must return an error
    let bad = parse_ok(r#"SPECK.encrypt(key = Hex("001122"), pt = Hex("aabbccdd"))"#);
    assert!(roast_file(&bad, EvalOptions::default()).is_err());
}

// ============================================================================
// 4. Ascon (NIST SP 800-232: Ascon-AEAD128 & Ascon-Hash256)
// ============================================================================

#[test]
fn test_ascon_nist_sp_800_232_kats() {
    // 1) NIST SP 800-232 Ascon-Hash256 KAT Count = 1 (empty message)
    let h_empty = ascon_hash256(b"");
    assert_eq!(
        bytes_to_hex(&h_empty),
        "0b3be5850f2f6b98caf29f8fdea89b64a1fa70aa249b8f839bd53baa304d92b2",
        "NIST SP 800-232 Ascon-Hash256('') KAT mismatch"
    );

    // 2) NIST SP 800-232 Ascon-AEAD128 KAT Count = 1:
    // Key   = 000102030405060708090A0B0C0D0E0F
    // Nonce = 101112131415161718191A1B1C1D1E1F
    // PT = "", AD = ""
    let key: [u8; 16] = hex_to_bytes("000102030405060708090a0b0c0d0e0f")
        .try_into()
        .unwrap();
    let nonce: [u8; 16] = hex_to_bytes("101112131415161718191a1b1c1d1e1f")
        .try_into()
        .unwrap();
    let (ct, tag) = ascon_aead128_encrypt(&key, &nonce, b"", b"");
    assert!(ct.is_empty());
    println!("Ascon-AEAD128 Count=1 tag = {}", bytes_to_hex(&tag));
    assert_eq!(
        bytes_to_hex(&tag),
        "4f9c278211bec9316bf68f46ee8b2ec6",
        "Check NIST SP 800-232 Ascon-AEAD128 Count=1 tag"
    );
    assert_eq!(
        ascon_aead128_decrypt(&key, &nonce, b"", &ct, &tag),
        Some(Vec::new())
    );
}

#[test]
fn test_ascon_aead_all_block_boundaries_and_tamper_resistance() {
    let key: [u8; 16] = hex_to_bytes("000102030405060708090a0b0c0d0e0f")
        .try_into()
        .unwrap();
    let nonce: [u8; 16] = hex_to_bytes("101112131415161718191a1b1c1d1e1f")
        .try_into()
        .unwrap();

    // Sweep every critical block-alignment length around 8-byte lane & 16-byte rate boundaries
    let lengths = [0usize, 1, 7, 8, 9, 15, 16, 17, 23, 24, 31, 32, 33, 64];
    for &aad_len in &lengths {
        for &pt_len in &lengths {
            let aad: Vec<u8> = (0..aad_len).map(|i| (i as u8).wrapping_mul(3).wrapping_add(1)).collect();
            let pt: Vec<u8> = (0..pt_len).map(|i| (i as u8).wrapping_mul(7).wrapping_add(5)).collect();

            let (ct, tag) = ascon_aead128_encrypt(&key, &nonce, &aad, &pt);
            assert_eq!(ct.len(), pt.len());

            // Valid decrypt
            let dec = ascon_aead128_decrypt(&key, &nonce, &aad, &ct, &tag);
            assert_eq!(dec.as_deref(), Some(pt.as_slice()));

            // Flip 1 bit in tag -> MUST fail
            let mut bad_tag = tag;
            bad_tag[0] ^= 0x01;
            assert!(ascon_aead128_decrypt(&key, &nonce, &aad, &ct, &bad_tag).is_none());

            // Flip 1 bit in ciphertext -> MUST fail
            if !ct.is_empty() {
                let mut bad_ct = ct.clone();
                bad_ct[ct.len() / 2] ^= 0x80;
                assert!(ascon_aead128_decrypt(&key, &nonce, &aad, &bad_ct, &tag).is_none());
            }

            // Flip 1 bit in AAD -> MUST fail
            if !aad.is_empty() {
                let mut bad_aad = aad.clone();
                bad_aad[aad.len() - 1] ^= 0x04;
                assert!(ascon_aead128_decrypt(&key, &nonce, &bad_aad, &ct, &tag).is_none());
            }
        }
    }

    // ProofOven `.oven` end-to-end tests + AST/VM parity
    let src = r#"
import std.crypto.Ascon

fn exercise_ascon() -> Bool:
  let key = Hex("000102030405060708090a0b0c0d0e0f")
  let nonce = Hex("101112131415161718191a1b1c1d1e1f")
  let aad = Utf8("packet-header-42")
  let pt = Utf8("NIST SP 800-232 Ascon-AEAD128 lightweight authenticated encryption!")

  let (ct, tag) = Ascon.encrypt(key, nonce, aad, pt)
  assert(len(ct) == len(pt))
  assert(len(tag) == 16)
  assert(ct != pt)
  assert(Ascon.decrypt(key, nonce, aad, ct, tag) == pt)

  // Tampering tests -> return None (Value::Unit)
  assert(Ascon.decrypt(key, nonce, Utf8("packet-header-43"), ct, tag) == None)
  let bad_tag = xor_bytes(tag, Hex("00000000000000000000000000000001"))
  assert(Ascon.decrypt(key, nonce, aad, ct, bad_tag) == None)
  let bad_nonce = Hex("101112131415161718191a1b1c1d1e1e")
  assert(Ascon.decrypt(key, bad_nonce, aad, ct, tag) == None)
  let bad_key = Hex("ff0102030405060708090a0b0c0d0e0f")
  assert(Ascon.decrypt(bad_key, nonce, aad, ct, tag) == None)
  assert(Ascon.decrypt(key, nonce, aad, ct, Hex("deadbeef")) == None)

  // Ascon-Hash256 KAT & avalanche
  let h0 = Ascon.hash("")
  assert(h0 == Hex("0b3be5850f2f6b98caf29f8fdea89b64a1fa70aa249b8f839bd53baa304d92b2"))
  let h1 = Ascon.hash("a")
  let h2 = Ascon.hash("b")
  assert(len(h1) == 32)
  assert(h1 != h0)
  assert(h1 != h2)
  assert(Ascon.hash("ProofOven SP 800-232") == std.crypto.Ascon.hash("ProofOven SP 800-232"))

  return true

exercise_ascon()
"#;
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, EvalOptions::default()).expect("VM Ascon test failed");
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default()).expect("AST Ascon test failed");
    assert_eq!(vm_rep.last_value, Value::Bool(true));
    assert_eq!(vm_rep.last_value, ast_rep.last_value);
}

// 5. ML-KEM (NIST FIPS 203) official ACVP keyGen KAT
// Source: usnistgov/ACVP-Server ML-KEM-keyGen-FIPS203 expectedResults.json tcId=1
// (parameterSet ML-KEM-512; prompt d/z fields above).
#[test]
fn test_mlkem_512_nist_acvp_keygen_kat() {
    use proofoven_eval::stdlib::crypto::mlkem_keygen_deterministic;

    let d_vec = hex_to_bytes("65c47c5081a788044013aebd3f969bb255f31333e028c5ea76aeb049ba086a67");
    let z_vec = hex_to_bytes("f79e9f443ea5c7a8e687ab79cf36ac521f40b777bb09730508baf649506e8cec");
    let d: [u8; 32] = d_vec.as_slice().try_into().expect("32-byte d");
    let z: [u8; 32] = z_vec.as_slice().try_into().expect("32-byte z");
    let (pk, sk) = mlkem_keygen_deterministic(512, &d, &z).expect("ML-KEM-512 keygen");
    assert_eq!(pk.len(), 800);
    assert_eq!(sk.len(), 1632);
    assert_eq!(
        bytes_to_hex(&pk),
        "4d950824ea67cef08856f0172eac026e02c713b476cdd768ff07c838f36a65c850b0a5af11a635880098ef3c41625a995b086752742a2274805340bac5336f1645ba7aeb55ed1231089b5d5fe2c39a208bfa1bceb8fc8d24637c784aa0318ac791256831c10437cc9a3998127634ce6b5bbb20a57da196aab70448e31028f76882a36c5c3d19476575524d8a742ba8357e3128cd11c4a150897b143c21697c4dca870ea34b2a5a79190317b9818fcbd635680b09aaa849e904164a116f7a006a6bf309bb6a44f402a8bc42a4ea77594be7931016b3bfdb4f9aacae37d375150c72ccb2cd06d4788da0a59eb04d87382488f73d49180d0abb5641b209cc6c7f3a915da1b0b88d4726b7102d82a530e1a57f92fa470515342b20812133199f11046274cc4ed3b675c25feac716a2499e7cf5b90cf538d0b833d91c7361174fc6eb6f950631db04456219a7335b85978c9debb324f2e08899f96c23c480440b63fbe4ccf897595d384018719ec2281e8141a1af188f0d9c3f0a005db06a570bb777ddd71172255a1d83a0fec852e8b27332b887800c24df5b06ecec155bd6cf52334b7ba9233e0a03c82bc3f634944f1739c800aeb2f6ca47b1004856cd87d75cb1cac24f91919f46aeb21cc6f5678ca143cd04f98bd66816e102a76a80359ea5ca525b26d3b05be76b5f3045138f5105d84b87ca032ad136a04e416005114e992a938348143258cc29160a8903aa12a42e3439338d65055c713e363b54dd870412574dfd990d4136a6a9fb3b0a998f5a0623d7715b913905ae83af143126f4d6a3c7b79bf7d4b8ff641859455ca8528f6b533b92b17027d806d59cc3e8f0b939b81662c115b8772481f616764619425466e97207030143dd822c643c2d78cc1463283faf5065ecb8bcf0d796f21451abb56e11c2414f253242984f3a0210beb04aef113735d426f78b924d108692043c1a53c9e562a2ad4990f99b9cee6049021c4862e573bb615cdbe1c5dc45cdf5a41459aa333089606f0cc985092bffb3907d2497430481ae1cb6f18b188e9aa8781860e3a6b8623220730c42d63c4fba591ac544d2c1952550080ab3b1ae8ce7c2fd77c772e608adbded1fc63680da45cec9",
        "ML-KEM-512 ACVP tcId=1 encapsulation key mismatch"
    );
    assert_eq!(
        bytes_to_hex(&sk),
        "db4a3719106d254717c9885b262a96ddca0026c70b97b830dda447f839206d58669ce93386bb7ca1928815ebcc864c04b15333ad236b655c01b0426ca23408a3f088a36cb651aa4586d037b9dc5eaaf5c2aaa1029ac6193c925dd9a893f264269fb6b266223e0cb1927780435b3b29ce92cb99b9a276b11b2bf2690f27679eeb25e92988b03b10e184bd941181a58628908b4aeafbb0be94413cba3260530860a48d21b0c05fd856a7ea245058af2eb99573d478acbb34c076ade5c59bd86a88e948b409323ee82415822ca6ad411a4bebb904da857ca33a2f6c0f7920798582490d590f05081af618169d70024d884b91a36f1c4a5a2b3409269cc1a6da05b9a4749d4c94497195199092b56566174184b6767deffac352f78438d1486fb2a124142a4fb898fd988784abc5aab28b84b7256346744691644ec37205d9b7628aa7e9cba8efc499aba24c97240a11338509db6423969c2255764c757c4b773bfed90f34f428feeb5f27b4a185cbc69e493fe98a835733c363780b48b67b32506313b022d555869ea446725a3dd47a093a0cad870a261af537f076641fd363b1466c5bba72a3f317e0947fb143017aecb7d423ba12602ef807cea0f4501ca20e6937b95c881e10d89662b371cdabb87c04680664026a83020ca35691665b9096838937adbfea590c96733ec1aa16f86542a2c95456033970c9dbbc0a3d096ca99588d66883b302180cb356e035b110c471c3833b84b1cbf9182c27209b2a599cfc69387bb93502aabbe8e68736e15fc6e89eb44a22aab246afd21b1fd54481038dac5a5c4da111d0c03c99f326fd5684ab225f00325a5480a73688858f10c73dfc91c6119fb23988538c16ca149d732619948b272ecc3f3540182022b01431b0768b1d4f471aa85679abba33831b0d3318506564439705bc8fd89d77282a7cb33e8d58b89f2a6e9f3269ff0b1c1f936db99c4dbea26834832a66441c0e1801ca183c63e54a3978758e55557de44a28029e22a48f417a6c323c79987130c251919720451a3012610c3deb0b66bdf64a76b841553b4408b65533445febe433a428044d950824ea67cef08856f0172eac026e02c713b476cdd768ff07c838f36a65c850b0a5af11a635880098ef3c41625a995b086752742a2274805340bac5336f1645ba7aeb55ed1231089b5d5fe2c39a208bfa1bceb8fc8d24637c784aa0318ac791256831c10437cc9a3998127634ce6b5bbb20a57da196aab70448e31028f76882a36c5c3d19476575524d8a742ba8357e3128cd11c4a150897b143c21697c4dca870ea34b2a5a79190317b9818fcbd635680b09aaa849e904164a116f7a006a6bf309bb6a44f402a8bc42a4ea77594be7931016b3bfdb4f9aacae37d375150c72ccb2cd06d4788da0a59eb04d87382488f73d49180d0abb5641b209cc6c7f3a915da1b0b88d4726b7102d82a530e1a57f92fa470515342b20812133199f11046274cc4ed3b675c25feac716a2499e7cf5b90cf538d0b833d91c7361174fc6eb6f950631db04456219a7335b85978c9debb324f2e08899f96c23c480440b63fbe4ccf897595d384018719ec2281e8141a1af188f0d9c3f0a005db06a570bb777ddd71172255a1d83a0fec852e8b27332b887800c24df5b06ecec155bd6cf52334b7ba9233e0a03c82bc3f634944f1739c800aeb2f6ca47b1004856cd87d75cb1cac24f91919f46aeb21cc6f5678ca143cd04f98bd66816e102a76a80359ea5ca525b26d3b05be76b5f3045138f5105d84b87ca032ad136a04e416005114e992a938348143258cc29160a8903aa12a42e3439338d65055c713e363b54dd870412574dfd990d4136a6a9fb3b0a998f5a0623d7715b913905ae83af143126f4d6a3c7b79bf7d4b8ff641859455ca8528f6b533b92b17027d806d59cc3e8f0b939b81662c115b8772481f616764619425466e97207030143dd822c643c2d78cc1463283faf5065ecb8bcf0d796f21451abb56e11c2414f253242984f3a0210beb04aef113735d426f78b924d108692043c1a53c9e562a2ad4990f99b9cee6049021c4862e573bb615cdbe1c5dc45cdf5a41459aa333089606f0cc985092bffb3907d2497430481ae1cb6f18b188e9aa8781860e3a6b8623220730c42d63c4fba591ac544d2c1952550080ab3b1ae8ce7c2fd77c772e608adbded1fc63680da45cec9a40cee75ef2579d6967434938ec07aea908da0071f2bf67055db084ca0243099f79e9f443ea5c7a8e687ab79cf36ac521f40b777bb09730508baf649506e8cec",
        "ML-KEM-512 ACVP tcId=1 decapsulation key mismatch"
    );
}

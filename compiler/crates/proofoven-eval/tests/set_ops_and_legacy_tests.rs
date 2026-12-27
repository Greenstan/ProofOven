use proofoven_eval::{
    all_primitive_meta, lookup_primitive_meta, roast_file, roast_file_ast_only, run_tests,
    EvalOptions, SecurityStatus, Value,
};
use std::time::Instant;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    proofoven_syntax::parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"))
}

fn assert_ast_vm_parity(src: &str) -> Value {
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, EvalOptions::default()).expect("VM roast_file failed");
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default()).expect("AST roast_file failed");
    assert_eq!(
        vm_rep.last_value, ast_rep.last_value,
        "VM vs AST parity mismatch!\nVM:  {}\nAST: {}",
        vm_rep.last_value, ast_rep.last_value
    );
    vm_rep.last_value
}

#[test]
fn test_set_ops_ast_vm_parity() {
    let src = r#"
fn exercise_sets() -> Int:
  A = { 1, 2, 3, 4, 2, 3 }
  B = { 3, 4, 5, 6 }
  C = { 1, 2 }
  E = empty_set

  // Cardinality & dedup
  assert(|A| == 4)
  assert(|B| == 4)
  assert(|E| == 0)
  assert(sum(A) == 10)

  // Union & Intersection
  U = A union B
  I = A inter B
  assert(U == { 1, 2, 3, 4, 5, 6 })
  assert(|U| == 6)
  assert(sum(U) == 21)
  assert(I == { 3, 4 })
  assert(|I| == 2)
  assert(sum(I) == 7)

  // Set difference: operator `-` and builtins `diff`, `set_diff`
  D1 = A - B
  D2 = diff(A, B)
  D3 = set_diff(A, B)
  assert(D1 == { 1, 2 })
  assert(D1 == D2)
  assert(D2 == D3)
  assert(B - A == { 5, 6 })
  assert(A - A == empty_set)
  assert(A - E == A)
  assert(E - A == empty_set)

  // Symmetric difference: operator `xor` and builtin `sym_diff`
  S1 = A xor B
  S2 = sym_diff(A, B)
  assert(S1 == { 1, 2, 5, 6 })
  assert(S1 == S2)
  assert(A xor A == empty_set)
  assert(A xor E == A)
  assert(sum(S1) == 14)

  // Subset & Superset operators (`<=`, `<`, `>=`, `>`) and builtins (`is_subset`, `is_superset`)
  assert(C <= A)
  assert(C < A)
  assert(A <= A)
  assert(!(A < A))
  assert(!(A <= B))
  assert(!(A < B))
  assert(E <= A)
  assert(E < A)
  assert(E <= E)
  assert(!(E < E))

  assert(A >= C)
  assert(A > C)
  assert(A >= A)
  assert(!(A > A))
  assert(!(A >= B))
  assert(!(A > B))
  assert(A >= E)
  assert(A > E)

  assert(is_subset(C, A))
  assert(is_subset(A, A))
  assert(is_subset(E, A))
  assert(!is_subset(A, C))
  assert(!is_subset(A, B))

  assert(is_superset(A, C))
  assert(is_superset(A, A))
  assert(is_superset(A, E))
  assert(!is_superset(C, A))
  assert(!is_superset(A, B))

  // Algebraic identities
  assert(((A - B) union (A inter B)) == A)
  assert((A xor B) == ((A - B) union (B - A)))
  assert(((A inter B) <= A) and ((A inter B) <= B))
  assert((A <= (A union B)) and (B <= (A union B)))

  return |U| * 1000 + |I| * 100 + |D1| * 10 + |S1|

exercise_sets()
"#;
    let val = assert_ast_vm_parity(src);
    assert_eq!(val, Value::Int(6224));
}

#[test]
fn test_set_ops_string_and_bytes_parity() {
    let src = r#"
fn exercise_typed_sets() -> Bool:
  S1 = { "alpha", "beta", "gamma", "alpha" }
  S2 = { "beta", "gamma", "delta" }
  assert(|S1| == 3)
  assert((S1 inter S2) == { "beta", "gamma" })
  assert((S1 union S2) == { "alpha", "beta", "gamma", "delta" })
  assert((S1 - S2) == { "alpha" })
  assert((S1 xor S2) == { "alpha", "delta" })
  assert({ "beta" } < S1)
  assert(S1 >= { "alpha", "gamma" })

  B1 = { Hex("0102"), Hex("0304"), Hex("0506") }
  B2 = { Hex("0304"), Hex("0708") }
  assert(|B1 inter B2| == 1)
  assert((B1 - B2) == { Hex("0102"), Hex("0506") })
  assert((B1 xor B2) == { Hex("0102"), Hex("0506"), Hex("0708") })
  return true

exercise_typed_sets()
"#;
    let val = assert_ast_vm_parity(src);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn test_set_ops_2000_element_linear_performance() {
    let src = r#"
fn perf_sets() -> Int:
  A = set(range(0, 2000))
  B = set(range(1000, 3000))
  C = set(range(500, 1500))

  U = A union B
  I = A inter B
  D = A - B
  SD = A xor B
  D2 = diff(B, A)
  SD2 = sym_diff(A, B)

  assert(|A| == 2000)
  assert(|B| == 2000)
  assert(|U| == 3000)
  assert(|I| == 1000)
  assert(|D| == 1000)
  assert(|D2| == 1000)
  assert(|SD| == 2000)
  assert(SD == SD2)
  assert(I <= A)
  assert(I < A)
  assert(A >= I)
  assert(A > I)
  assert(U >= A)
  assert(U > B)
  assert(is_subset(C, U))
  assert(is_superset(U, C))
  assert(!is_subset(A, B))
  assert(!(A <= B))
  assert(sum(I) == 1499500)
  return |U| + |I| + |D| + |SD|

perf_sets()
"#;
    let ast = parse_ok(src);

    // Warm-up / compile + run under VM and measure wall-clock time
    let t0 = Instant::now();
    let vm_rep = roast_file(&ast, EvalOptions::default()).expect("VM 2000-elem set test failed");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(vm_rep.last_value, Value::Int(7000));
    assert!(
        elapsed_ms < 50.0,
        "2,000-element set ops took {elapsed_ms:.2} ms (expected < 50 ms for O(|A|+|B|))"
    );

    // Also verify AST-vs-VM parity on the 2,000-element workload
    let ast_rep =
        roast_file_ast_only(&ast, EvalOptions::default()).expect("AST 2000-elem set test failed");
    assert_eq!(vm_rep.last_value, ast_rep.last_value);
}

#[test]
fn test_std_classical_ciphers_kats() {
    let src = r#"
import std.classical.{Caesar, Vigenere, Affine, Substitution, Hill, OTP}

test "Caesar text and numeric Z_26":
  assert(std.classical.Caesar.encrypt("HELLO", 3) == "KHOOR")
  assert(Caesar.decrypt("KHOOR", 3) == "HELLO")
  assert(Caesar.encrypt("Attack at Dawn!", 5) == "Fyyfhp fy Ifbs!")
  assert(Caesar.decrypt("Fyyfhp fy Ifbs!", 5) == "Attack at Dawn!")
  nums = [0, 1, 25]
  cnums = Caesar.encrypt(nums, 3)
  assert(cnums == [3, 4, 2])
  assert(Caesar.decrypt(cnums, 3) == nums)

test "Vigenere KAT and round-trip":
  ct = Vigenere.encrypt("ATTACKATDAWN", "LEMON")
  assert(ct == "LXFOPVEFRNHR")
  assert(Vigenere.decrypt(ct, "LEMON") == "ATTACKATDAWN")
  ct2 = Vigenere.encrypt("Attack at dawn!", "LEMON")
  assert(Vigenere.decrypt(ct2, "LEMON") == "Attack at dawn!")

test "Affine KAT and round-trip":
  ct = Affine.encrypt("AFFINECIPHER", 5, 8)
  assert(ct == "IHHWVCSWFRCP")
  assert(Affine.decrypt(ct, 5, 8) == "AFFINECIPHER")
  nums = [0, 5, 8, 13, 4]
  cnums = Affine.encrypt(nums, 5, 8)
  assert(Affine.decrypt(cnums, 5, 8) == nums)

test "Substitution cipher bijection round-trip":
  perm = "QWERTYUIOPASDFGHJKLZXCVBNM"
  ct = Substitution.encrypt("Hello, ProofOven!", perm)
  assert(ct == "Itssg, HkggyGctf!")
  assert(Substitution.decrypt(ct, perm) == "Hello, ProofOven!")

test "Hill 2x2 cipher KAT over Z_26":
  K = [[3, 3], [2, 5]]
  ct = Hill.encrypt("HELP", K)
  assert(ct == "HIAT")
  assert(Hill.decrypt(ct, K) == "HELP")
  // Also test flat 4-element key form
  assert(Hill.encrypt("HELP", [3, 3, 2, 5]) == "HIAT")

test "OTP bytes round-trip":
  pt = Utf8("secret message!")
  key = Hex("0102030405060708090a0b0c0d0e0f")
  ct = OTP.encrypt(pt, key)
  assert(ct != pt)
  assert(OTP.decrypt(ct, key) == pt)
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run_tests failed");
    assert_eq!(outcomes.len(), 6);
    for o in outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }
}

#[test]
fn test_std_classical_error_cases() {
    // Affine with gcd(a, 26) != 1 must fail
    let bad_affine = parse_ok(r#"std.classical.Affine.encrypt("HELLO", 2, 3)"#);
    assert!(roast_file(&bad_affine, EvalOptions::default()).is_err());

    let bad_affine2 = parse_ok(r#"std.classical.Affine.encrypt("HELLO", 13, 1)"#);
    assert!(roast_file(&bad_affine2, EvalOptions::default()).is_err());

    // Hill with singular matrix mod 26 (det = 0 or even) must fail
    let bad_hill = parse_ok(r#"std.classical.Hill.encrypt("HELP", [[2, 4], [1, 2]])"#);
    assert!(roast_file(&bad_hill, EvalOptions::default()).is_err());

    // Substitution with duplicate letters must fail
    let bad_sub =
        parse_ok(r#"std.classical.Substitution.encrypt("HI", "AAAAAAAAAAAAAAAAAAAAAAAAAA")"#);
    assert!(roast_file(&bad_sub, EvalOptions::default()).is_err());

    // OTP with key shorter than plaintext must fail
    let bad_otp = parse_ok(r#"std.classical.OTP.encrypt(Hex("01020304"), Hex("aabb"))"#);
    assert!(roast_file(&bad_otp, EvalOptions::default()).is_err());
}

#[test]
fn test_std_legacy_kats() {
    let src = r#"
import std.legacy.{DES, TripleDES, RC4, MD5, SHA1, CRC32, AES_ECB, AES_CBC_NoMAC, TextbookRSA}

test "MD5 RFC 1321 KATs":
  assert(MD5("") == Hex("d41d8cd98f00b204e9800998ecf8427e"))
  assert(MD5("a") == Hex("0cc175b9c0f1b6a831c399e269772661"))
  assert(MD5("abc") == Hex("900150983cd24fb0d6963f7d28e17f72"))
  assert(MD5("message digest") == Hex("f96b697d7cb7938d525a2f31aaf161d0"))
  assert(std.legacy.MD5("abc") == Hex("900150983cd24fb0d6963f7d28e17f72"))

test "SHA1 FIPS 180-4 KATs":
  assert(SHA1("") == Hex("da39a3ee5e6b4b0d3255bfef95601890afd80709"))
  assert(SHA1("abc") == Hex("a9993e364706816aba3e25717850c26c9cd0d89d"))
  assert(SHA1("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") == Hex("84983e441c3bd26ebaae4aa1f95129e5e54670f1"))

test "CRC32 IEEE 802.3 KATs":
  assert(CRC32("123456789") == 0xcbf43926)
  assert(CRC32("") == 0)

test "RC4 RFC 6229 KATs and round-trip":
  // RFC 6229 Section 2 (40-bit key 0102030405, offset 0, 16 bytes)
  key40 = Hex("0102030405")
  zeros16 = Hex("00000000000000000000000000000000")
  ks = RC4.encrypt(key40, zeros16)
  assert(ks == Hex("b2396305f03dc027ccc3524a0a1118a8"))

  // Classic Key / Plaintext vector
  ct = RC4.encrypt(Utf8("Key"), Utf8("Plaintext"))
  assert(ct == Hex("bbf316e8d940af0ad3"))
  assert(RC4.decrypt(Utf8("Key"), ct) == Utf8("Plaintext"))

test "DES FIPS 46-3 KATs and round-trip":
  pt = Hex("0123456789abcdef")
  key = Hex("133457799bbcdff1")
  ct = DES.encrypt(pt, key)
  assert(ct == Hex("85e813540f0ab405"))
  assert(DES.decrypt(ct, key) == pt)

  // All-zero block and key NIST KAT
  z = Hex("0000000000000000")
  assert(DES.encrypt(z, z) == Hex("8ca64de9c1b123a7"))
  assert(DES.decrypt(Hex("8ca64de9c1b123a7"), z) == z)

test "TripleDES 2-key and 3-key EDE":
  pt = Hex("0123456789abcdef")
  k1 = Hex("133457799bbcdff1")
  k2 = Hex("0e329232ea6d0d73")
  k3 = Hex("8787878787878787")

  // Degenerate K1 == K2 == K3 matches single DES!
  k_same = k1 || k1 || k1
  assert(TripleDES.encrypt(pt, k_same) == DES.encrypt(pt, k1))

  // 3-key (24-byte) round-trip
  key24 = k1 || k2 || k3
  ct24 = TripleDES.encrypt(pt, key24)
  assert(ct24 != DES.encrypt(pt, k1))
  assert(TripleDES.decrypt(ct24, key24) == pt)

  // 2-key (16-byte) EDE round-trip (K3 = K1)
  key16 = k1 || k2
  ct16 = TripleDES.encrypt(pt, key16)
  assert(TripleDES.decrypt(ct16, key16) == pt)
  assert(ct16 == TripleDES.encrypt(pt, k1 || k2 || k1))

test "AES_ECB multi-block KAT and ECB penguin weakness":
  // FIPS 197 Appendix B single-block vector repeated twice
  blk = Hex("3243f6a8885a308d313198a2e0370734")
  key = Hex("2b7e151628aed2a6abf7158809cf4f3c")
  expected_blk = Hex("3925841d02dc09fbdc118597196a0b32")
  pt2 = blk || blk
  ct2 = AES_ECB.encrypt(pt2, key)
  // Identical plaintext blocks produce identical ciphertext blocks!
  assert(ct2 == (expected_blk || expected_blk))
  assert(AES_ECB.decrypt(ct2, key) == pt2)

test "AES_CBC_NoMAC PKCS#7 round-trip and IV sensitivity":
  key = Hex("2b7e151628aed2a6abf7158809cf4f3c")
  iv1 = Hex("000102030405060708090a0b0c0d0e0f")
  iv2 = Hex("ff0102030405060708090a0b0c0d0e0f")

  pt = Utf8("Hello unauthenticated CBC!")
  ct1 = AES_CBC_NoMAC.encrypt(pt, key, iv1)
  ct2 = AES_CBC_NoMAC.encrypt(pt, key, iv2)
  assert(len(ct1) == 32)
  assert(ct1 != ct2)
  assert(AES_CBC_NoMAC.decrypt(ct1, key, iv1) == pt)
  assert(AES_CBC_NoMAC.decrypt(ct2, key, iv2) == pt)

  // Block-aligned 16-byte plaintext gets full 16-byte padding block
  pt16 = Hex("00112233445566778899aabbccddeeff")
  ct16 = AES_CBC_NoMAC.encrypt(pt16, key, iv1)
  assert(len(ct16) == 32)
  assert(AES_CBC_NoMAC.decrypt(ct16, key, iv1) == pt16)

test "TextbookRSA round-trip and multiplicative homomorphism":
  // p = 61, q = 53 => n = 3233, phi = 3120, e = 17, d = 2753
  n = 3233
  e = 17
  d = 2753
  m1 = 65
  m2 = 42
  c1 = TextbookRSA.encrypt(m1, e, n)
  c2 = TextbookRSA.encrypt(m2, e, n)
  assert(c1 == 2790)
  assert(TextbookRSA.decrypt(c1, d, n) == m1)
  assert(TextbookRSA.decrypt(c2, d, n) == m2)
  // Malleability: E(m1) * E(m2) mod n == E(m1 * m2 mod n)
  c_prod = (c1 * c2) % n
  assert(TextbookRSA.decrypt(c_prod, d, n) == (m1 * m2) % n)
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run_tests failed");
    assert_eq!(outcomes.len(), 9);
    for o in outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }
}

#[test]
fn test_aes_cbc_nomac_bad_padding_error() {
    // Flipping the last ciphertext byte corrupts PKCS#7 padding -> observable padding oracle error
    let src = r#"
key = Hex("2b7e151628aed2a6abf7158809cf4f3c")
iv  = Hex("000102030405060708090a0b0c0d0e0f")
bad_ct = Hex("00000000000000000000000000000000")
std.legacy.AES_CBC_NoMAC.decrypt(bad_ct, key, iv)
"#;
    let ast = parse_ok(src);
    let err = roast_file(&ast, EvalOptions::default()).unwrap_err();
    assert!(
        err.contains("padding"),
        "expected PKCS#7 padding error, got: {err}"
    );
}

#[test]
fn test_legacy_and_classical_not_exposed_in_root_global_namespace() {
    // Legacy/classical primitives must stay safely isolated inside `std.legacy.*` / `std.classical.*`
    for bare in ["DES", "MD5", "SHA1", "RC4", "Caesar", "Vigenere", "AES_ECB"] {
        let ast = parse_ok(bare);
        assert!(
            roast_file(&ast, EvalOptions::default()).is_err(),
            "'{bare}' should NOT be a bare global; it must live under std.legacy / std.classical"
        );
    }
}

#[test]
fn test_primitive_meta_registry_coverage_and_lookup() {
    let all = all_primitive_meta();
    assert!(
        all.len() >= 28,
        "expected at least 28 primitives in registry, got {}",
        all.len()
    );

    let modern = [
        ("AES128", SecurityStatus::Secure),
        ("ChaCha20", SecurityStatus::Secure),
        ("SHA256", SecurityStatus::Secure),
        ("SHA3_256", SecurityStatus::Secure),
        ("BLAKE3", SecurityStatus::Secure),
        ("HMAC_SHA256", SecurityStatus::Secure),
        ("P256", SecurityStatus::Secure),
        ("Ristretto255", SecurityStatus::Secure),
        ("BLS12_381", SecurityStatus::Secure),
        ("MLKEM", SecurityStatus::StandardizedPqc),
        ("Shamir", SecurityStatus::Secure),
        ("ElGamal", SecurityStatus::Secure),
        ("SigmaBullets", SecurityStatus::Secure),
    ];
    let classical = [
        ("Caesar", SecurityStatus::Toy),
        ("Vigenere", SecurityStatus::Toy),
        ("Affine", SecurityStatus::Toy),
        ("Substitution", SecurityStatus::Toy),
        ("Hill", SecurityStatus::Toy),
        ("OTP", SecurityStatus::Theoretical),
    ];
    let legacy = [
        ("DES", SecurityStatus::Broken),
        ("TripleDES", SecurityStatus::Legacy),
        ("RC4", SecurityStatus::Broken),
        ("MD5", SecurityStatus::Broken),
        ("SHA1", SecurityStatus::Broken),
        ("CRC32", SecurityStatus::Broken),
        ("AES_ECB", SecurityStatus::Broken),
        ("AES_CBC_NoMAC", SecurityStatus::Broken),
        ("TextbookRSA", SecurityStatus::Broken),
    ];

    for (id, expected_status) in modern.iter().chain(classical.iter()).chain(legacy.iter()) {
        let meta = lookup_primitive_meta(id)
            .unwrap_or_else(|| panic!("missing PrimitiveMeta for '{id}'"));
        assert_eq!(meta.id, *id);
        assert_eq!(meta.status, *expected_status, "wrong status for {id}");
        assert!(!meta.namespace.is_empty());
        assert!(!meta.assumptions.is_empty());
        assert!(!meta.classical_bits.is_empty());
        assert!(!meta.quantum_bits.is_empty());
        assert!(!meta.standards.is_empty());
        assert!(!meta.known_attacks.is_empty());
        assert!(!meta.detection.is_empty());
        assert!(!meta.replacement.is_empty());

        // Qualified lookup `namespace.id` and case-insensitive lookup must work too
        let qualified = format!("{}.{}", meta.namespace, meta.id);
        assert_eq!(lookup_primitive_meta(&qualified), Some(meta));
        assert_eq!(lookup_primitive_meta(&id.to_lowercase()), Some(meta));
    }

    assert!(lookup_primitive_meta("NonExistentPrimitive").is_none());

    // Verify serde serialization works cleanly
    let json = serde_json::to_string(all).expect("PrimitiveMeta serialization failed");
    assert!(json.contains("\"StandardizedPqc\""));
    assert!(json.contains("\"std.legacy\""));
    assert!(json.contains("\"std.classical\""));
}

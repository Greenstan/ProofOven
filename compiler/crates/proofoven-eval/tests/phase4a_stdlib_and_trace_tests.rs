use proofoven_eval::{
    lookup_primitive_meta, roast_file, roast_file_ast_only, EvalOptions, SecurityStatus, Value,
};
use proofoven_syntax::parse;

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

fn eval_val(src: &str, opts: EvalOptions) -> Value {
    let ast = parse_ok(src);
    roast_file(&ast, opts)
        .unwrap_or_else(|e| panic!("eval failed: {e}"))
        .last_value
}

fn eval_bytes(src: &str, opts: EvalOptions) -> Vec<u8> {
    match eval_val(src, opts) {
        Value::Bytes(b) => b,
        other => panic!("expected Value::Bytes, got {other:?}"),
    }
}

// ============================================================================
// 1. Opt-In Primitive Subcomponent Tracing
// ============================================================================

#[test]
fn test_sha256_trace_fips180_4_abc_and_session_tracing() {
    let src = r#"
let tr = std.crypto.SHA256_trace("abc")
let d = std.crypto.SHA256("abc")
assert(tr.digest == d)
assert(len(tr.padded_blocks) == 1)
assert(len(tr.schedule[0]) == 64)
assert(len(tr.rounds[0]) == 64)
assert(len(tr.initial_h) == 8)
assert(tr.initial_h[0] == 0x6a09e667)
assert(tr.initial_h[7] == 0x5be0cd19)
assert(tr.schedule[0][0] == 0x61626380)
assert(tr.schedule[0][15] == 0x00000018)
assert(tr.schedule[0][16] == 0x61626380)
assert(tr.schedule[0][17] == 0x000f0000)
tr
"#;
    let tr = eval_val(src, EvalOptions::default());
    let Value::Map(m) = tr else {
        panic!("expected Map from SHA256_trace");
    };
    let digest = match m.get("digest").unwrap() {
        Value::Bytes(b) => b.clone(),
        other => panic!("expected digest Bytes, got {other:?}"),
    };
    assert_eq!(
        digest,
        hex_decode("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        "FIPS 180-4 SHA256(\"abc\") digest mismatch"
    );

    // Check round 0 and round 63 states against FIPS 180-4 "abc" compression invariants
    let rounds_blk0 = match m.get("rounds").unwrap() {
        Value::List(blks) => match &blks[0] {
            Value::List(rs) => rs,
            other => panic!("expected list of rounds, got {other:?}"),
        },
        other => panic!("expected list of blocks, got {other:?}"),
    };
    let r0: Vec<u32> = match &rounds_blk0[0] {
        Value::List(xs) => xs.iter().map(|v| v.as_i128().unwrap() as u32).collect(),
        other => panic!("expected round state list, got {other:?}"),
    };
    // FIPS 180-4 "abc" t=0: b..h are shifted from H0 (except e = H0[3] + temp1)
    assert_eq!(r0[1], 0x6a09_e667);
    assert_eq!(r0[2], 0xbb67_ae85);
    assert_eq!(r0[3], 0x3c6e_f372);
    assert_eq!(r0[5], 0x510e_527f);
    assert_eq!(r0[6], 0x9b05_688c);
    assert_eq!(r0[7], 0x1f83_d9ab);

    let r63: Vec<u32> = match &rounds_blk0[63] {
        Value::List(xs) => xs.iter().map(|v| v.as_i128().unwrap() as u32).collect(),
        other => panic!("expected round 63 state list, got {other:?}"),
    };
    let h0: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let mut reconstructed = Vec::with_capacity(32);
    for i in 0..8 {
        reconstructed.extend_from_slice(&h0[i].wrapping_add(r63[i]).to_be_bytes());
    }
    assert_eq!(
        reconstructed, digest,
        "H0 + round[63] must equal final SHA-256 digest"
    );

    // Session trace_into_primitives: false (zero overhead) vs true (64 round events)
    let ast = parse_ok(r#"std.crypto.SHA256("abc")"#);
    let rep_off = roast_file(&ast, EvalOptions::default()).unwrap();
    assert_eq!(
        rep_off
            .trace
            .iter()
            .filter(|e| e.kind == "primitive.sha256.round")
            .count(),
        0,
        "trace_into_primitives=false must emit 0 SHA-256 round trace events"
    );

    let mut opts_on = EvalOptions::default();
    opts_on.trace_into_primitives = true;
    let rep_on = roast_file(&ast, opts_on).unwrap();
    assert_eq!(
        rep_on
            .trace
            .iter()
            .filter(|e| e.kind == "primitive.sha256.round")
            .count(),
        64,
        "trace_into_primitives=true must emit 64 SHA-256 round trace events for 1-block message"
    );
    assert_eq!(rep_on.last_value, rep_off.last_value);
}

#[test]
fn test_aes128_trace_fips197_appendix_b_and_session_tracing() {
    let src = r#"
let pt  = std.text.Hex.decode("3243f6a8885a308d313198a2e0370734")
let key = std.text.Hex.decode("2b7e151628aed2a6abf7158809cf4f3c")
let tr  = std.crypto.AES128_trace(pt = pt, key = key)
let ct  = std.crypto.AES128.encrypt(pt = pt, key = key)
assert(tr.ciphertext == ct)
assert(tr.ciphertext == std.text.Hex.decode("3925841d02dc09fbdc118597196a0b32"))
assert(tr.initial_state == std.text.Hex.decode("193de3bea0f4e22b9ac68d2ae9f84808"))
assert(len(tr.round_keys) == 11)
assert(len(tr.rounds) == 10)
assert(tr.round_keys[1] == std.text.Hex.decode("a0fafe1788542cb123a339392a6c7605"))
assert(tr.rounds[0].after_sub_bytes == std.text.Hex.decode("d42711aee0bf98f1b8b45de51e415230"))
assert(tr.rounds[0].after_shift_rows == std.text.Hex.decode("d4bf5d30e0b452aeb84111f11e2798e5"))
assert(tr.rounds[0].after_mix_columns == std.text.Hex.decode("046681e5e0cb199a48f8d37a2806264c"))
assert(tr.rounds[0].after_add_round_key == std.text.Hex.decode("a49c7ff2689f352b6b5bea43026a5049"))
assert(tr.rounds[9].after_add_round_key == ct)
tr.ciphertext
"#;
    let ct = eval_bytes(src, EvalOptions::default());
    assert_eq!(ct, hex_decode("3925841d02dc09fbdc118597196a0b32"));

    // Opt-in session tracing on AES128.encrypt
    let ast = parse_ok(
        r#"
let pt  = std.text.Hex.decode("3243f6a8885a308d313198a2e0370734")
let key = std.text.Hex.decode("2b7e151628aed2a6abf7158809cf4f3c")
std.crypto.AES128.encrypt(pt = pt, key = key)
"#,
    );
    let rep_off = roast_file(&ast, EvalOptions::default()).unwrap();
    assert_eq!(
        rep_off
            .trace
            .iter()
            .filter(|e| e.kind == "primitive.aes128.round")
            .count(),
        0
    );

    let mut opts_on = EvalOptions::default();
    opts_on.trace_into_primitives = true;
    let rep_on = roast_file(&ast, opts_on).unwrap();
    assert_eq!(
        rep_on
            .trace
            .iter()
            .filter(|e| e.kind == "primitive.aes128.round")
            .count(),
        11,
        "trace_into_primitives=true must emit initial + 10 round AES-128 trace events"
    );
    assert_eq!(rep_on.last_value, rep_off.last_value);
}

#[test]
fn test_chacha20_trace_rfc8439_section_2_3_2_and_ntt_trace() {
    let src = r#"
let key = std.text.Hex.decode("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
let nonce = std.text.Hex.decode("000000090000004a00000000")
let tr = std.crypto.ChaCha20_trace(key, nonce, 1)
assert(len(tr.initial_state) == 16)
assert(tr.initial_state[0] == 0x61707865)
assert(tr.initial_state[12] == 1)
assert(len(tr.double_rounds) == 10)
assert(len(tr.double_rounds[9]) == 16)
tr.keystream
"#;
    let ks = eval_bytes(src, EvalOptions::default());
    assert_eq!(
        ks,
        hex_decode(
            "10f1e7e4d13b5915500fdd1fa32071c4\
             c7d1f4c733c068030422aa9ac3d46c4e\
             d2826446079faa0914c2d705d98b02a2\
             b5129cd1de164eb9cbd083e8a2503c4e"
        ),
        "RFC 8439 §2.3.2 ChaCha20 keystream block mismatch"
    );

    let ntt_src = r#"
let poly = [1, 2, 3, 4, 5, 6, 7, 8]
let tr = std.poly.NTT_trace(poly)
let expected = std.poly.ntt(poly)
assert(tr.result == expected)
assert(len(tr.stages) == 3)
assert(tr.stages[2] == expected)
assert(std.poly.intt(tr.result) == poly)
true
"#;
    assert_eq!(eval_val(ntt_src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// 2. NIST SP 800-38D AES-128-GCM (Test Cases 1-4 + Tamper Rejection)
// ============================================================================

#[test]
fn test_aes_gcm_nist_sp800_38d_cases_1_to_4_and_tamper() {
    let src = r#"
// Test Case 1: K=0^128, IV=0^96, P="", A=""
let k1 = std.text.Hex.decode("00000000000000000000000000000000")
let iv1 = std.text.Hex.decode("000000000000000000000000")
let (ct1, tag1) = std.crypto.AES_GCM.encrypt(k1, iv1, "", "")
assert(len(ct1) == 0)
assert(tag1 == std.text.Hex.decode("58e2fccefa7e3061367f1d57a4e7455a"))
assert(std.crypto.AES_GCM.decrypt(k1, iv1, "", ct1, tag1) == std.text.Hex.decode(""))

// Test Case 2: K=0^128, IV=0^96, P=0^128, A=""
let p2 = std.text.Hex.decode("00000000000000000000000000000000")
let (ct2, tag2) = std.crypto.AES_GCM.encrypt(k1, iv1, "", p2)
assert(ct2 == std.text.Hex.decode("0388dace60b6a392f328c2b971b2fe78"))
assert(tag2 == std.text.Hex.decode("ab6e47d42cec13bdf53a67b21257bddf"))
assert(std.crypto.AES_GCM.decrypt(k1, iv1, "", ct2, tag2) == p2)

// Test Case 3: 64-byte plaintext, empty AAD
let k3 = std.text.Hex.decode("feffe9928665731c6d6a8f9467308308")
let iv3 = std.text.Hex.decode("cafebabefacedbaddecaf888")
let p3 = std.text.Hex.decode("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255")
let (ct3, tag3) = std.crypto.AES_GCM.encrypt(k3, iv3, "", p3)
assert(ct3 == std.text.Hex.decode("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985"))
assert(tag3 == std.text.Hex.decode("4d5c2af327cd64a62cf35abd2ba6fab4"))
assert(std.crypto.AES_GCM.decrypt(k3, iv3, "", ct3, tag3) == p3)

// Test Case 4: 60-byte plaintext + 20-byte AAD
let p4 = std.text.Hex.decode("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39")
let a4 = std.text.Hex.decode("feedfacedeadbeeffeedfacedeadbeefabaddad2")
let (ct4, tag4) = std.crypto.AES_GCM.encrypt(k3, iv3, a4, p4)
assert(ct4 == std.text.Hex.decode("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091"))
assert(tag4 == std.text.Hex.decode("5bc94fbc3221a5db94fae95ae7121a47"))
assert(std.crypto.AES_GCM.decrypt(k3, iv3, a4, ct4, tag4) == p4)
true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));

    // Tag tamper rejection
    let bad_tag = parse_ok(
        r#"
let k = std.text.Hex.decode("feffe9928665731c6d6a8f9467308308")
let iv = std.text.Hex.decode("cafebabefacedbaddecaf888")
let (ct, _) = std.crypto.AES_GCM.encrypt(k, iv, "aad", "hello")
let bad_tag = std.text.Hex.decode("00000000000000000000000000000000")
std.crypto.AES_GCM.decrypt(k, iv, "aad", ct, bad_tag)
"#,
    );
    assert!(roast_file(&bad_tag, EvalOptions::default()).is_err());

    // AAD tamper rejection
    let bad_aad = parse_ok(
        r#"
let k = std.text.Hex.decode("feffe9928665731c6d6a8f9467308308")
let iv = std.text.Hex.decode("cafebabefacedbaddecaf888")
let (ct, tag) = std.crypto.AES_GCM.encrypt(k, iv, "aad", "hello")
std.crypto.AES_GCM.decrypt(k, iv, "aad-tampered", ct, tag)
"#,
    );
    assert!(roast_file(&bad_aad, EvalOptions::default()).is_err());
}

// ============================================================================
// 3. RFC 8439 §2.8.2 ChaCha20-Poly1305 + Tamper Rejection
// ============================================================================

#[test]
fn test_chacha20_poly1305_rfc8439_section_2_8_2_and_tamper() {
    let src = r#"
let key = std.text.Hex.decode("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")
let nonce = std.text.Hex.decode("070000004041424344454647")
let aad = std.text.Hex.decode("50515253c0c1c2c3c4c5c6c7")
let pt = "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
let (ct, tag) = std.crypto.ChaCha20_Poly1305.encrypt(key, nonce, aad, pt)
assert(ct == std.text.Hex.decode("d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116"))
assert(tag == std.text.Hex.decode("1ae10b594f09e26a7e902ecbd0600691"))
let dec = std.crypto.ChaCha20_Poly1305.decrypt(key, nonce, aad, ct, tag)
assert(dec == std.text.Utf8.encode(pt))
true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));

    // Tamper rejection
    let bad = parse_ok(
        r#"
let key = std.text.Hex.decode("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")
let nonce = std.text.Hex.decode("070000004041424344454647")
let (ct, tag) = std.crypto.ChaCha20_Poly1305.encrypt(key, nonce, "aad", "secret")
std.crypto.ChaCha20_Poly1305.decrypt(key, nonce, "wrong", ct, tag)
"#,
    );
    assert!(roast_file(&bad, EvalOptions::default()).is_err());
}

// ============================================================================
// 4. NIST SP 800-38B AES-128-CMAC (0, 16, 40, 64 bytes)
// ============================================================================

#[test]
fn test_aes_cmac_nist_sp800_38b_vectors() {
    let src = r#"
let key = std.text.Hex.decode("2b7e151628aed2a6abf7158809cf4f3c")

let t0 = std.crypto.AES_CMAC.mac(key = key, msg = "")
assert(t0 == std.text.Hex.decode("bb1d6929e95937287fa37d129b756746"))
assert(std.crypto.AES_CMAC.verify(key = key, msg = "", tag = t0))

let m16 = std.text.Hex.decode("6bc1bee22e409f96e93d7e117393172a")
let t16 = std.crypto.AES_CMAC.mac(key = key, msg = m16)
assert(t16 == std.text.Hex.decode("070a16b46b4d4144f79bdd9dd04a287c"))
assert(std.crypto.AES_CMAC.verify(key = key, msg = m16, tag = t16))
assert(!std.crypto.AES_CMAC.verify(key = key, msg = m16, tag = t0))

let m40 = std.text.Hex.decode("6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411")
let t40 = std.crypto.AES_CMAC.mac(key = key, msg = m40)
assert(t40 == std.text.Hex.decode("dfa66747de9ae63030ca32611497c827"))

let m64 = std.text.Hex.decode("6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710")
let t64 = std.crypto.AES_CMAC.mac(key = key, msg = m64)
assert(t64 == std.text.Hex.decode("51f0bebf7e3b9d92fc49741779363cfe"))
true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// 5. SP 800-38A Block Modes (CFB / OFB / CTR) & Legacy CBC_MAC Forgery
// ============================================================================

#[test]
fn test_block_modes_roundtrip_error_propagation_and_cbc_mac_forgery() {
    let src = r#"
let key = std.text.Hex.decode("2b7e151628aed2a6abf7158809cf4f3c")
let iv  = std.text.Hex.decode("000102030405060708090a0b0c0d0e0f")
// 3 full blocks (48 bytes)
let pt  = std.text.Hex.decode("6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52ef")

// Round-trip all three modes
let ct_cfb = std.crypto.AES_CFB.encrypt(data = pt, key = key, iv = iv)
assert(std.crypto.AES_CFB.decrypt(data = ct_cfb, key = key, iv = iv) == pt)

let ct_ofb = std.crypto.AES_OFB.encrypt(data = pt, key = key, iv = iv)
assert(std.crypto.AES_OFB.decrypt(data = ct_ofb, key = key, iv = iv) == pt)

let ct_ctr = std.crypto.AES_CTR.encrypt(data = pt, key = key, iv = iv)
assert(std.crypto.AES_CTR.decrypt(data = ct_ctr, key = key, iv = iv) == pt)

// Error propagation: flip byte 0 by 0x01
let mask = std.text.Hex.decode("010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000")
let dec_ctr_flip = std.crypto.AES_CTR.decrypt(data = xor_bytes(ct_ctr, mask), key = key, iv = iv)
let dec_ofb_flip = std.crypto.AES_OFB.decrypt(data = xor_bytes(ct_ofb, mask), key = key, iv = iv)
let dec_cfb_flip = std.crypto.AES_CFB.decrypt(data = xor_bytes(ct_cfb, mask), key = key, iv = iv)

// CTR and OFB: only byte 0 differs
assert(xor_bytes(dec_ctr_flip, pt) == mask)
assert(xor_bytes(dec_ofb_flip, pt) == mask)

// CFB-128: byte 0 flips by 0x01, block 1 (bytes 16..32) is garbled, block 2 (bytes 32..48) recovers!
let cfb_diff = xor_bytes(dec_cfb_flip, pt)
assert(cfb_diff[0] == 1)
assert(cfb_diff[32] == 0 && cfb_diff[47] == 0)

// Raw CBC_MAC variable-length forgery identity:
// Given t1 = CBC_MAC(k, m1) and t2 = CBC_MAC(k, m2),
// forged = m1 || (m2 ^ t1) has CBC_MAC(k, forged) == t2!
let m1 = std.text.Hex.decode("00112233445566778899aabbccddeeff")
let m2 = std.text.Hex.decode("ffeeddccbbaa99887766554433221100")
let t1 = std.legacy.CBC_MAC.mac(key, m1)
let t2 = std.legacy.CBC_MAC.mac(key, m2)
let forged_blk2 = xor_bytes(m2, t1)
let forged = m1 || forged_blk2
assert(std.legacy.CBC_MAC.mac(key, forged) == t2)
true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// 6. Concrete Algebraic Poseidon2 (Goldilocks t=8, d=7, R_F=8, R_P=22)
// ============================================================================

#[test]
fn test_concrete_poseidon2_algebraic_invertibility_and_avalanche() {
    let src = r#"
// Both callable `Poseidon2(...)` and `Poseidon2.hash([...])` work and match
let h1 = std.crypto.Poseidon2(1, 2, 3)
let h2 = std.crypto.Poseidon2.hash([1, 2, 3])
let h3 = std.crypto.Poseidon2(1, 2, 4)
assert(h1 == h2)
assert(h1 != h3)
assert(h1 >= 0 && h1 < std.crypto.Poseidon2.prime)

// Algebraic permutation invertibility: permute_inv(permute(state)) == state
let st = [0, 1, 2, 3, 4, 5, 6, 7]
let out = std.crypto.Poseidon2.permute(st)
assert(out != st)
let back = std.crypto.Poseidon2.permute_inv(out)
assert(back == st)

// Non-zero avalanche on single-lane delta
let st2 = [1, 1, 2, 3, 4, 5, 6, 7]
let out2 = std.crypto.Poseidon2.permute(st2)
assert(out[0] != out2[0] && out[7] != out2[7])
true
"#;
    let ast = parse_ok(src);
    let vm_res = roast_file(&ast, EvalOptions::default()).unwrap().last_value;
    let ast_res = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap()
        .last_value;
    assert_eq!(vm_res, Value::Bool(true));
    assert_eq!(ast_res, Value::Bool(true));

    // Verify metadata updated to concrete Poseidon2
    let meta = lookup_primitive_meta("Poseidon2").expect("Poseidon2 meta missing");
    assert_eq!(meta.status, SecurityStatus::Secure);
    assert!(
        !meta.assumptions.contains("Symbolic Mock"),
        "Poseidon2 metadata should no longer say Symbolic Mock: {}",
        meta.assumptions
    );
}

// ============================================================================
// 7. Trapdoor Permutations, Textbook PK, Goldreich-Levin, Math, RailFence, DoubleDES
// ============================================================================

#[test]
fn test_rabin_goldwasser_micali_paillier_and_goldreich_levin() {
    let clean_src = r#"
// Rabin Blum-integer TDP round-trip on QR_n
let (n_rab, (p_rab, q_rab)) = std.crypto.Rabin.keygen(64)
assert(p_rab % 4 == 3 && q_rab % 4 == 3)
assert(p_rab * q_rab == n_rab)
let x_qr = std.crypto.Rabin.eval(n_rab, 12345)
let y_rab = std.crypto.Rabin.eval(n_rab, x_qr)
let x_inv = std.crypto.Rabin.invert(p_rab, q_rab, y_rab)
assert(x_inv == x_qr)
assert(std.crypto.Rabin.eval(n_rab, x_inv) == y_rab)

// Goldwasser-Micali IND-CPA + XOR homomorphism over all 4 bit pairs
let (gm_pk, gm_sk) = std.crypto.GoldwasserMicali.keygen(64)
let (n_gm, _) = gm_pk
let c0 = std.crypto.GoldwasserMicali.encrypt(gm_pk, 0)
let c1 = std.crypto.GoldwasserMicali.encrypt(gm_pk, 1)
assert(std.crypto.GoldwasserMicali.decrypt(gm_sk, c0) == 0)
assert(std.crypto.GoldwasserMicali.decrypt(gm_sk, c1) == 1)
assert(std.crypto.GoldwasserMicali.decrypt(gm_sk, (c0 * c0) % n_gm) == 0)
assert(std.crypto.GoldwasserMicali.decrypt(gm_sk, (c0 * c1) % n_gm) == 1)
assert(std.crypto.GoldwasserMicali.decrypt(gm_sk, (c1 * c0) % n_gm) == 1)
assert(std.crypto.GoldwasserMicali.decrypt(gm_sk, (c1 * c1) % n_gm) == 0)

// Paillier additive homomorphism
let (p_pk, p_sk) = std.crypto.Paillier.keygen(64)
let (n_p, _) = p_pk
let m1 = 42
let m2 = 1337
let cp1 = std.crypto.Paillier.encrypt(p_pk, m1)
let cp2 = std.crypto.Paillier.encrypt(p_pk, m2)
assert(std.crypto.Paillier.decrypt(p_sk, cp1) == m1)
assert(std.crypto.Paillier.decrypt(p_sk, cp2) == m2)
let c_sum = (cp1 * cp2) % (n_p * n_p)
assert(std.crypto.Paillier.decrypt(p_sk, c_sum) == (m1 + m2) % n_p)

// Goldreich-Levin hard-core predicate <x, r> mod 2
assert(std.crypto.goldreich_levin_bit(0b1011, 0b1101) == 0)
assert(std.crypto.goldreich_levin_bit(0b1111, 0b1101) == 1)
assert(std.crypto.goldreich_levin_bit(std.text.Hex.decode("ff0f"), std.text.Hex.decode("0101")) == 0)
assert(std.crypto.goldreich_levin_bit(std.text.Hex.decode("ff0f"), std.text.Hex.decode("0103")) == 1)
assert(std.crypto.goldreich_levin_bit([1, 0, 1, 1], [1, 1, 1, 1]) == 1)
true
"#;
    assert_eq!(
        eval_val(clean_src, EvalOptions::default()),
        Value::Bool(true)
    );
}

#[test]
fn test_math_totient_primitive_root_railfence_and_double_des() {
    let src = r#"
// std.math additions
assert(std.math.totient(1) == 1)
assert(std.math.totient(12) == 4)
assert(std.math.totient(36) == 12)
assert(std.math.totient(97) == 96)
assert(std.math.totient(1000003) == 1000002)

assert(std.math.is_primitive_root(3, 7))
assert(!std.math.is_primitive_root(2, 7))
assert(std.math.is_primitive_root(5, 23))
assert(!std.math.is_primitive_root(4, 23))
assert(std.math.find_generator(2) == 1)
assert(std.math.find_generator(7) == 3)
assert(std.math.find_generator(23) == 5)
assert(std.math.is_primitive_root(std.math.find_generator(101), 101))

// std.classical.RailFence
let rf_ct = std.classical.RailFence.encrypt("WEAREDISCOVEREDFLEEATONCE", 3)
assert(rf_ct == "WECRLTEERDSOEEFEAOCAIVDEN")
assert(std.classical.RailFence.decrypt(rf_ct, 3) == "WEAREDISCOVEREDFLEEATONCE")

// std.legacy.DoubleDES
let pt = std.text.Hex.decode("0123456789abcdef")
let k1 = std.text.Hex.decode("133457799bbcdff1")
let k2 = std.text.Hex.decode("0e329232ea6d0d73")
let dd_ct = std.legacy.DoubleDES.encrypt(pt, k1, k2)
let manual = std.legacy.DES.encrypt(std.legacy.DES.encrypt(pt, k1), k2)
assert(dd_ct == manual)
assert(std.legacy.DoubleDES.decrypt(dd_ct, k1, k2) == pt)
true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));

    // Legacy/classical additions remain isolated from root global namespace
    for bare in ["RailFence", "DoubleDES", "CBC_MAC"] {
        let ast = parse_ok(bare);
        assert!(
            roast_file(&ast, EvalOptions::default()).is_err(),
            "'{bare}' should NOT be exposed in root global namespace"
        );
    }

    // Metadata coverage for new primitives
    for (id, expected) in [
        ("AES_GCM", SecurityStatus::Secure),
        ("ChaCha20_Poly1305", SecurityStatus::Secure),
        ("AES_CMAC", SecurityStatus::Secure),
        ("AES_CFB", SecurityStatus::Legacy),
        ("AES_OFB", SecurityStatus::Legacy),
        ("AES_CTR", SecurityStatus::Legacy),
        ("Rabin", SecurityStatus::Theoretical),
        ("GoldwasserMicali", SecurityStatus::Theoretical),
        ("Paillier", SecurityStatus::Secure),
        ("RailFence", SecurityStatus::Toy),
        ("DoubleDES", SecurityStatus::Broken),
        ("CBC_MAC", SecurityStatus::Broken),
    ] {
        let meta = lookup_primitive_meta(id).unwrap_or_else(|| panic!("missing meta for {id}"));
        assert_eq!(meta.status, expected);
    }
}

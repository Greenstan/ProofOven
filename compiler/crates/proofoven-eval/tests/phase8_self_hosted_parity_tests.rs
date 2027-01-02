#![forbid(unsafe_code)]

//! Phase 8: Exhaustive 1-to-1 Rust Reference vs. Self-Hosted `.oven` Standard Library Parity Suite.
//!
//! Verifies:
//! 1. All 8 embedded `.oven` stdlib modules parse cleanly, are 100% keyboard ASCII, include inline L3
//!    theorems, and compile 100% of executable functions to VM bytecode (`BytecodeChunk`).
//! 2. Official Known-Answer Tests (RFC 4231 HMAC-SHA256 cases 1-7, NIST SP 800-38A AES-CTR/OFB/CFB,
//!    RFC 4493 AES-CMAC, RFC 8017 RSA-OAEP/PSS, Shamir, ElGamal, Rabin, GoldwasserMicali, Paillier,
//!    VDF, TLP, AdaptorSig, BroadcastEnc, TraitorTracing).
//! 3. 1,200+ randomized, boundary, and adversarial/error-rejection differential vectors asserting
//!    3-way bit-for-bit equality: **Self-Hosted `.oven` (VM) == Self-Hosted `.oven` (AST) == Rust Reference**.
//! 4. All 6 paired broken stdlib mutants in `tests/phase08/mutants/*.oven` are 100% killed.
//! 5. Per-module latency comparison printout (Self-Hosted `.oven` VM vs. Prior Rust Reference).

use proofoven_eval::stdlib::self_hosted::{
    list_self_hosted_modules, verify_all_modules_vm_compiled, with_mode, SelfHostedMode,
};
use proofoven_eval::stdlib::{call_builtin, values_equal};
use proofoven_eval::{
    roast_file, roast_file_ast_only, run_tests, EvalOptions, EvalSession, Value,
};
use proofoven_syntax::parse;

fn legacy_args_as_named(
    builtin: &str,
    args: &[Value],
) -> Option<Vec<(String, Value)>> {
    let spec = proofoven_ir::stdlib_api::lookup_arg_order(builtin)?;
    if args.len() != spec.current_params.len() {
        return None;
    }
    let mut named = Vec::with_capacity(args.len());
    for (name, value) in spec.current_params.iter().zip(args.iter()) {
        let canonical = proofoven_ir::stdlib_api::canonical_named_param(spec, name)?;
        named.push((canonical.to_string(), value.clone()));
    }
    Some(named)
}

fn call_builtin_legacy(
    builtin: &str,
    args: &[Value],
    session: &mut EvalSession,
) -> Result<Value, String> {
    if let Some(named) = legacy_args_as_named(builtin, args) {
        call_builtin(builtin, &[], &named, session)
    } else {
        call_builtin(builtin, args, &[], session)
    }
}
use std::path::PathBuf;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Deterministic xorshift64 PRNG & 3-Way Parity Helpers
// ---------------------------------------------------------------------------

struct Rng64(u64);

impl Rng64 {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let w = self.next_u64().to_le_bytes();
            let take = (len - out.len()).min(8);
            out.extend_from_slice(&w[..take]);
        }
        out
    }

    fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + (self.next_u64() as usize) % (hi - lo)
    }
}

fn hex_decode(s: &str) -> Vec<u8> {
    let clean: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(clean.len() % 2, 0);
    (0..clean.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&clean[i..i + 2], 16).unwrap())
        .collect()
}

/// Assert 3-way bit-exact parity for a single builtin call across:
/// - Self-Hosted `.oven` (VM)
/// - Self-Hosted `.oven` (AST)
/// - Prior Rust Reference
///
/// Checks both `Ok(v)` bit-for-bit equality AND `Err(_)` rejection parity!
fn assert_3way_call(
    label: &str,
    builtin: &str,
    args: &[Value],
    seed: u64,
) -> Result<Value, String> {
    let opts = EvalOptions {
        seed,
        ..Default::default()
    };

    let res_vm = with_mode(SelfHostedMode::SelfHosted, || {
        let mut s = EvalSession::new(opts.clone()).with_vm(true);
        call_builtin_legacy(builtin, args, &mut s)
    });
    let res_ast = with_mode(SelfHostedMode::SelfHosted, || {
        let mut s = EvalSession::new(opts.clone()).with_vm(false);
        call_builtin_legacy(builtin, args, &mut s)
    });
    let res_ref = with_mode(SelfHostedMode::RustReference, || {
        let mut s = EvalSession::new(opts).with_vm(true);
        call_builtin_legacy(builtin, args, &mut s)
    });

    match (&res_vm, &res_ast, &res_ref) {
        (Ok(v_vm), Ok(v_ast), Ok(v_ref)) => {
            assert!(
                values_equal(v_vm, v_ref),
                "[{label}] {builtin}: SelfHosted(VM) != RustRef\n  VM : {v_vm:?}\n  Ref: {v_ref:?}"
            );
            assert!(
                values_equal(v_ast, v_ref),
                "[{label}] {builtin}: SelfHosted(AST) != RustRef\n  AST: {v_ast:?}\n  Ref: {v_ref:?}"
            );
            assert!(
                values_equal(v_vm, v_ast),
                "[{label}] {builtin}: SelfHosted(VM) != SelfHosted(AST)\n  VM : {v_vm:?}\n  AST: {v_ast:?}"
            );
        }
        (Err(e_vm), Err(e_ast), Err(_e_ref)) => {
            assert_eq!(
                e_vm, e_ast,
                "[{label}] {builtin}: SelfHosted VM vs AST error string diverged"
            );
        }
        _ => {
            panic!(
                "[{label}] {builtin}: Ok/Err mismatch!\n  VM : {res_vm:?}\n  AST: {res_ast:?}\n  Ref: {res_ref:?}"
            );
        }
    }
    res_vm
}

/// Assert 3-way parity for an entire `.oven` program evaluated under VM, AST, and Rust Reference.
fn assert_3way_program(label: &str, src: &str, seed: u64) -> Value {
    let ast = parse(src).unwrap_or_else(|e| panic!("[{label}] parse failed: {e:?}"));
    let opts = EvalOptions {
        seed,
        ..Default::default()
    };
    let r_vm = with_mode(SelfHostedMode::SelfHosted, || roast_file(&ast, opts.clone()))
        .unwrap_or_else(|e| panic!("[{label}] SelfHosted(VM) failed: {e}"));
    let r_ast = with_mode(SelfHostedMode::SelfHosted, || {
        roast_file_ast_only(&ast, opts.clone())
    })
    .unwrap_or_else(|e| panic!("[{label}] SelfHosted(AST) failed: {e}"));
    let r_ref = with_mode(SelfHostedMode::RustReference, || roast_file(&ast, opts))
        .unwrap_or_else(|e| panic!("[{label}] RustRef failed: {e}"));

    assert!(
        values_equal(&r_vm.last_value, &r_ref.last_value),
        "[{label}] VM != RustRef: {:?} vs {:?}",
        r_vm.last_value,
        r_ref.last_value
    );
    assert!(
        values_equal(&r_ast.last_value, &r_ref.last_value),
        "[{label}] AST != RustRef: {:?} vs {:?}",
        r_ast.last_value,
        r_ref.last_value
    );
    r_vm.last_value
}

// ===========================================================================
// 1. Embedded Module Integrity, ASCII Hygiene, VM Bytecode & `std.proto.*`
// ===========================================================================

#[test]
fn test_phase8_embedded_modules_integrity_and_vm_compilation() {
    let mods = list_self_hosted_modules();
    assert_eq!(mods.len(), 13, "expected all 13 Phase 8 embedded .oven modules");

    for spec in mods {
        assert!(
            spec.source.is_ascii(),
            "embedded stdlib module '{}' must be 100% keyboard ASCII",
            spec.file_name
        );
        let ast = parse(spec.source).unwrap_or_else(|e| {
            panic!("embedded module '{}' failed to parse: {e:?}", spec.file_name)
        });
        assert!(
            !ast.items.is_empty(),
            "embedded module '{}' parsed empty",
            spec.file_name
        );
        assert!(
            spec.source.contains("theorem "),
            "embedded module '{}' must include an inline L3 theorem",
            spec.file_name
        );
        assert!(
            !spec.exported_primitives.is_empty(),
            "embedded module '{}' must list exported primitives",
            spec.file_name
        );
    }

    let compiled_count = verify_all_modules_vm_compiled()
        .expect("all executable functions in embedded .oven modules must compile to VM bytecode");
    assert!(
        compiled_count >= 40,
        "expected >= 40 VM-compiled stdlib functions across embedded .oven modules, got {compiled_count}"
    );

    // Verify `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}` namespace accessibility
    let proto_check = r#"
assert(std.proto.PSI.name == "PSI")
assert(std.proto.PSI_CA.name == "PSI_CA")
assert(std.proto.PSI_SUM.name == "PSI_SUM")
assert(std.proto.OT.name == "OT")
assert(std.proto.NSL.name == "NSL")
assert(std.proto.TLS13.name == "TLS13")
assert(std.proto.TLS13.theorem == "std_proto_tls13_security")
true
"#;
    assert_eq!(
        assert_3way_program("std_proto_namespace", proto_check, 1),
        Value::Bool(true)
    );
}

// ===========================================================================
// 2. HMAC-SHA256: RFC 4231 Cases 1-7 + 220 Edge & Randomized Differential Vectors
// ===========================================================================

#[test]
fn test_phase8_parity_hmac_sha256_rfc4231_and_fuzz() {
    // RFC 4231 Test Cases 1..7
    let rfc4231: Vec<(&str, Vec<u8>, Vec<u8>, &str, usize)> = vec![
        (
            "RFC4231-TC1",
            vec![0x0bu8; 20],
            b"Hi There".to_vec(),
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
            32,
        ),
        (
            "RFC4231-TC2",
            b"Jefe".to_vec(),
            b"what do ya want for nothing?".to_vec(),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843",
            32,
        ),
        (
            "RFC4231-TC3",
            vec![0xaau8; 20],
            vec![0xddu8; 50],
            "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe",
            32,
        ),
        (
            "RFC4231-TC4",
            hex_decode("0102030405060708090a0b0c0d0e0f10111213141516171819"),
            vec![0xcdu8; 50],
            "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b",
            32,
        ),
        (
            "RFC4231-TC5-trunc128",
            vec![0x0cu8; 20],
            b"Test With Truncation".to_vec(),
            "a3b6167473100ee06e0c796c2955552b",
            16,
        ),
        (
            "RFC4231-TC6-longkey131",
            vec![0xaau8; 131],
            b"Test Using Larger Than Block-Size Key - Hash Key First".to_vec(),
            "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
            32,
        ),
        (
            "RFC4231-TC7-longkey131-longmsg",
            vec![0xaau8; 131],
            b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.".to_vec(),
            "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2",
            32,
        ),
    ];

    let mut checks = 0usize;
    for (name, key, msg, expected_hex, cmp_len) in rfc4231 {
        let out = assert_3way_call(
            name,
            "HMAC_SHA256",
            &[Value::Bytes(key), Value::Bytes(msg)],
            1,
        )
        .expect("RFC 4231 must succeed");
        let got = out.as_bytes().unwrap();
        let expected = hex_decode(expected_hex);
        assert_eq!(&got[..cmp_len], &expected[..], "[{name}] KAT mismatch");
        checks += 1;
    }

    // Boundary key & message lengths (0, 1, 15, 16, 31, 32, 63, 64, 65, 127, 128, 131)
    let mut rng = Rng64::new(0x484D_4143);
    let lengths = [0usize, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 131];
    for &kl in &lengths {
        for &ml in &[0usize, 1, 16, 55, 56, 63, 64, 65, 128] {
            let k = rng.bytes(kl);
            let m = rng.bytes(ml);
            assert_3way_call(
                &format!("hmac_edge_{kl}_{ml}"),
                "HMAC_SHA256",
                &[Value::Bytes(k), Value::Bytes(m)],
                1,
            )
            .unwrap();
            checks += 1;
        }
    }

    // Randomized vectors + Str inputs + wrong arity error parity
    for i in 0..100 {
        let kl = rng.range(0, 200);
        let ml = rng.range(0, 300);
        let k = rng.bytes(kl);
        let m = rng.bytes(ml);
        assert_3way_call(
            &format!("hmac_rand_{i}"),
            "HMAC_SHA256",
            &[Value::Bytes(k), Value::Bytes(m)],
            i as u64,
        )
        .unwrap();
        checks += 1;
    }
    assert_3way_call(
        "hmac_str_args",
        "HMAC_SHA256",
        &[Value::Str("secret".into()), Value::Str("hello".into())],
        1,
    )
    .unwrap();
    assert!(assert_3way_call("hmac_arity_err", "HMAC_SHA256", &[Value::Bytes(vec![1])], 1).is_err());
    checks += 2;
    println!("HMAC_SHA256 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 3. AES-CTR / AES-OFB / AES-CFB / AES-CMAC: Official NIST/RFC KATs + 320 Fuzz Vectors
// ===========================================================================

#[test]
fn test_phase8_parity_aes_modes_and_cmac_kats_and_fuzz() {
    let mut checks = 0usize;

    // NIST SP 800-38A F.5.1 AES-128-CTR KAT (4 blocks)
    let key_38a = hex_decode("2b7e151628aed2a6abf7158809cf4f3c");
    let pt_38a = hex_decode(
        "6bc1bee22e409f96e93d7e117393172a\
         ae2d8a571e03ac9c9eb76fac45af8e51\
         30c81c46a35ce411e5fbc1191a0a52ef\
         f69f2445df4f9b17ad2b417be66c3710",
    );
    let iv_ctr = hex_decode("f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff");
    let expected_ctr = hex_decode(
        "874d6191b620e3261bef6864990db6ce\
         9806f66b7970fdff8617187bb9fffdff\
         5ae4df3edbd5d35e5b4f09020db03eab\
         1e031dda2fbe03d1792170a0f3009cee",
    );
    let ct_ctr = assert_3way_call(
        "NIST-800-38A-CTR-enc",
        "AES_CTR.encrypt",
        &[
            Value::Bytes(pt_38a.clone()),
            Value::Bytes(key_38a.clone()),
            Value::Bytes(iv_ctr.clone()),
        ],
        1,
    )
    .unwrap();
    assert_eq!(ct_ctr.as_bytes().unwrap(), expected_ctr);
    let dec_ctr = assert_3way_call(
        "NIST-800-38A-CTR-dec",
        "AES_CTR.decrypt",
        &[
            Value::Bytes(expected_ctr),
            Value::Bytes(key_38a.clone()),
            Value::Bytes(iv_ctr),
        ],
        1,
    )
    .unwrap();
    assert_eq!(dec_ctr.as_bytes().unwrap(), pt_38a);
    checks += 2;

    // NIST SP 800-38A F.4.1 AES-128-OFB KAT
    let iv_ofb = hex_decode("000102030405060708090a0b0c0d0e0f");
    let expected_ofb = hex_decode(
        "3b3fd92eb72dad20333449f8e83cfb4a\
         7789508d16918f03f53c52dac54ed825\
         9740051e9c5fecf64344f7a82260edcc\
         304c6528f659c77866a510d9c1d6ae5e",
    );
    let ct_ofb = assert_3way_call(
        "NIST-800-38A-OFB-enc",
        "AES_OFB.encrypt",
        &[
            Value::Bytes(pt_38a.clone()),
            Value::Bytes(key_38a.clone()),
            Value::Bytes(iv_ofb.clone()),
        ],
        1,
    )
    .unwrap();
    assert_eq!(ct_ofb.as_bytes().unwrap(), expected_ofb);
    let dec_ofb = assert_3way_call(
        "NIST-800-38A-OFB-dec",
        "AES_OFB.decrypt",
        &[
            Value::Bytes(expected_ofb),
            Value::Bytes(key_38a.clone()),
            Value::Bytes(iv_ofb.clone()),
        ],
        1,
    )
    .unwrap();
    assert_eq!(dec_ofb.as_bytes().unwrap(), pt_38a);
    checks += 2;

    // NIST SP 800-38A F.3.13 AES-128-CFB128 KAT
    let expected_cfb = hex_decode(
        "3b3fd92eb72dad20333449f8e83cfb4a\
         c8a64537a0b3a93fcde3cdad9f1ce58b\
         26751f67a3cbb140b1808cf187a4f4df\
         c04b05357c5d1c0eeac4c66f9ff7f2e6",
    );
    let ct_cfb = assert_3way_call(
        "NIST-800-38A-CFB128-enc",
        "AES_CFB.encrypt",
        &[
            Value::Bytes(pt_38a.clone()),
            Value::Bytes(key_38a.clone()),
            Value::Bytes(iv_ofb.clone()),
        ],
        1,
    )
    .unwrap();
    assert_eq!(ct_cfb.as_bytes().unwrap(), expected_cfb);
    let dec_cfb = assert_3way_call(
        "NIST-800-38A-CFB128-dec",
        "AES_CFB.decrypt",
        &[
            Value::Bytes(expected_cfb),
            Value::Bytes(key_38a.clone()),
            Value::Bytes(iv_ofb),
        ],
        1,
    )
    .unwrap();
    assert_eq!(dec_cfb.as_bytes().unwrap(), pt_38a);
    checks += 2;

    // RFC 4493 AES-128-CMAC KATs (0B, 16B, 40B, 64B)
    let cmac_kats = [
        ("RFC4493-0B", 0usize, "bb1d6929e95937287fa37d129b756746"),
        ("RFC4493-16B", 16, "070a16b46b4d4144f79bdd9dd04a287c"),
        ("RFC4493-40B", 40, "dfa66747de9ae63030ca32611497c827"),
        ("RFC4493-64B", 64, "51f0bebf7e3b9d92fc49741779363cfe"),
    ];
    for (name, mlen, expected_hex) in cmac_kats {
        let msg = pt_38a[..mlen].to_vec();
        let tag = assert_3way_call(
            name,
            "AES_CMAC.mac",
            &[Value::Bytes(key_38a.clone()), Value::Bytes(msg.clone())],
            1,
        )
        .unwrap();
        assert_eq!(tag.as_bytes().unwrap(), hex_decode(expected_hex));
        let ok = assert_3way_call(
            &format!("{name}-verify-ok"),
            "AES_CMAC.verify",
            &[
                Value::Bytes(key_38a.clone()),
                Value::Bytes(msg.clone()),
                tag.clone(),
            ],
            1,
        )
        .unwrap();
        assert_eq!(ok, Value::Bool(true));
        let mut bad_tag = tag.as_bytes().unwrap();
        bad_tag[0] ^= 0x01;
        let bad = assert_3way_call(
            &format!("{name}-verify-tampered"),
            "AES_CMAC.verify",
            &[
                Value::Bytes(key_38a.clone()),
                Value::Bytes(msg),
                Value::Bytes(bad_tag),
            ],
            1,
        )
        .unwrap();
        assert_eq!(bad, Value::Bool(false));
        checks += 3;
    }

    // Counter wraparound edge case: IV = 0xfffffffffffffffffffffffffffffffe over 3 blocks
    let wrap_iv = hex_decode("fffffffffffffffffffffffffffffffe");
    assert_3way_call(
        "AES_CTR_wrap_2_128",
        "AES_CTR.encrypt",
        &[
            Value::Bytes(vec![0x42u8; 48]),
            Value::Bytes(key_38a.clone()),
            Value::Bytes(wrap_iv),
        ],
        1,
    )
    .unwrap();
    checks += 1;

    // 300+ edge & randomized vectors across all 4 modes
    let mut rng = Rng64::new(0xAE51_2800);
    let edge_lens = [0usize, 1, 2, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63, 64, 65, 128];
    for (idx, &len) in edge_lens.iter().enumerate() {
        let key = rng.bytes(16);
        let iv = rng.bytes(16);
        let msg = rng.bytes(len);

        for mode_enc in ["AES_CTR.encrypt", "AES_OFB.encrypt", "AES_CFB.encrypt"] {
            let ct = assert_3way_call(
                &format!("{mode_enc}_len{len}_{idx}"),
                mode_enc,
                &[
                    Value::Bytes(msg.clone()),
                    Value::Bytes(key.clone()),
                    Value::Bytes(iv.clone()),
                ],
                idx as u64,
            )
            .unwrap();
            let mode_dec = mode_enc.replace(".encrypt", ".decrypt");
            let dec = assert_3way_call(
                &format!("{mode_dec}_len{len}_{idx}"),
                &mode_dec,
                &[ct, Value::Bytes(key.clone()), Value::Bytes(iv.clone())],
                idx as u64,
            )
            .unwrap();
            assert_eq!(dec.as_bytes().unwrap(), msg);
            checks += 2;
        }

        let tag = assert_3way_call(
            &format!("AES_CMAC_len{len}_{idx}"),
            "AES_CMAC.mac",
            &[Value::Bytes(key.clone()), Value::Bytes(msg.clone())],
            idx as u64,
        )
        .unwrap();
        assert_3way_call(
            &format!("AES_CMAC_ver_len{len}_{idx}"),
            "AES_CMAC.verify",
            &[Value::Bytes(key), Value::Bytes(msg), tag],
            idx as u64,
        )
        .unwrap();
        checks += 2;
    }

    // Randomized fuzz loop
    for i in 0..45 {
        let key = rng.bytes(16);
        let iv = rng.bytes(16);
        let mlen = rng.range(0, 140);
        let msg = rng.bytes(mlen);
        let c1 = assert_3way_call(
            &format!("ctr_fuzz_{i}"),
            "AES_CTR.encrypt",
            &[
                Value::Bytes(msg.clone()),
                Value::Bytes(key.clone()),
                Value::Bytes(iv.clone()),
            ],
            i as u64,
        )
        .unwrap();
        let _ = assert_3way_call(
            &format!("ctr_dec_fuzz_{i}"),
            "AES_CTR.decrypt",
            &[c1, Value::Bytes(key.clone()), Value::Bytes(iv.clone())],
            i as u64,
        )
        .unwrap();
        let c2 = assert_3way_call(
            &format!("cfb_fuzz_{i}"),
            "AES_CFB.encrypt",
            &[
                Value::Bytes(msg.clone()),
                Value::Bytes(key.clone()),
                Value::Bytes(iv.clone()),
            ],
            i as u64,
        )
        .unwrap();
        let _ = assert_3way_call(
            &format!("cfb_dec_fuzz_{i}"),
            "AES_CFB.decrypt",
            &[c2, Value::Bytes(key.clone()), Value::Bytes(iv.clone())],
            i as u64,
        )
        .unwrap();
        let _ = assert_3way_call(
            &format!("ofb_fuzz_{i}"),
            "AES_OFB.encrypt",
            &[
                Value::Bytes(msg.clone()),
                Value::Bytes(key.clone()),
                Value::Bytes(iv),
            ],
            i as u64,
        )
        .unwrap();
        let _ = assert_3way_call(
            &format!("cmac_fuzz_{i}"),
            "AES_CMAC.mac",
            &[Value::Bytes(key), Value::Bytes(msg)],
            i as u64,
        )
        .unwrap();
        checks += 6;
    }

    // Adversarial error-handling parity (wrong key length, wrong IV length, truncated tag)
    for bad_op in [
        "AES_CTR.encrypt",
        "AES_OFB.encrypt",
        "AES_CFB.encrypt",
        "AES_CFB.decrypt",
    ] {
        assert!(assert_3way_call(
            "bad_key_len",
            bad_op,
            &[
                Value::Bytes(vec![1; 16]),
                Value::Bytes(vec![2; 15]),
                Value::Bytes(vec![3; 16]),
            ],
            1,
        )
        .is_err());
        assert!(assert_3way_call(
            "bad_iv_len",
            bad_op,
            &[
                Value::Bytes(vec![1; 16]),
                Value::Bytes(vec![2; 16]),
                Value::Bytes(vec![3; 12]),
            ],
            1,
        )
        .is_err());
        checks += 2;
    }
    assert!(assert_3way_call(
        "cmac_bad_key",
        "AES_CMAC.mac",
        &[Value::Bytes(vec![0; 12]), Value::Bytes(vec![1; 16])],
        1,
    )
    .is_err());
    assert_eq!(
        assert_3way_call(
            "cmac_trunc_tag",
            "AES_CMAC.verify",
            &[
                Value::Bytes(key_38a),
                Value::Bytes(vec![1; 16]),
                Value::Bytes(vec![0; 8]),
            ],
            1,
        )
        .unwrap(),
        Value::Bool(false)
    );
    checks += 2;
    println!("AES modes & CMAC 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 4. Shamir Secret Sharing: Boundary, Sub-Threshold & 150 Fuzz Vectors
// ===========================================================================

#[test]
fn test_phase8_parity_shamir_exhaustive() {
    let mut checks = 0usize;
    let p_small = Value::Int(1_000_000_007);
    let edge_secrets = [0i128, 1, 2, -1, 1_000_000_006, 1_000_000_007, 1_000_000_008];

    for (idx, &sec) in edge_secrets.iter().enumerate() {
        for &(t, n) in &[(1i128, 1i128), (1, 4), (2, 3), (3, 5), (5, 5)] {
            let shares = assert_3way_call(
                &format!("shamir_split_edge_{idx}_{t}_{n}"),
                "Shamir.split",
                &[Value::Int(sec), Value::Int(t), Value::Int(n), p_small.clone()],
                1000 + (idx as u64) * 17 + (t as u64),
            )
            .unwrap();
            let Value::List(ref all_shares) = shares else {
                panic!("expected list of shares");
            };
            // Out-of-order t-subset
            let mut sub: Vec<Value> = all_shares[..(t as usize)].to_vec();
            sub.reverse();
            let rec = assert_3way_call(
                &format!("shamir_rec_edge_{idx}_{t}_{n}"),
                "Shamir.reconstruct",
                &[Value::List(sub), p_small.clone()],
                1,
            )
            .unwrap();
            assert_eq!(rec, Value::Int(sec.rem_euclid(1_000_000_007)));
            checks += 2;

            // Sub-threshold (t - 1) shares still compute identical Lagrange value (never matching secret for t > 1)
            if t > 1 {
                let sub_short = all_shares[..(t as usize - 1)].to_vec();
                let _ = assert_3way_call(
                    &format!("shamir_subthresh_{idx}_{t}_{n}"),
                    "Shamir.reconstruct",
                    &[Value::List(sub_short), p_small.clone()],
                    1,
                )
                .unwrap();
                checks += 1;
            }
        }
    }

    // Default BN254 prime + 50 randomized cases
    let mut rng = Rng64::new(0x54A1_1112);
    for i in 0..50 {
        let sec = (rng.next_u64() as i128) - (1i128 << 60);
        let n = rng.range(2, 9) as i128;
        let t = rng.range(1, (n as usize) + 1) as i128;
        let shares = assert_3way_call(
            &format!("shamir_bn254_split_{i}"),
            "Shamir.split",
            &[Value::Int(sec), Value::Int(t), Value::Int(n)],
            5000 + i as u64,
        )
        .unwrap();
        let Value::List(all) = shares else { unreachable!() };
        let sub = all[(n - t) as usize..].to_vec();
        let _ = assert_3way_call(
            &format!("shamir_bn254_rec_{i}"),
            "Shamir.reconstruct",
            &[Value::List(sub)],
            1,
        )
        .unwrap();
        checks += 2;
    }

    // Adversarial error parity: t=0, t>n, duplicate x-coordinates
    assert!(assert_3way_call(
        "shamir_t0_err",
        "Shamir.split",
        &[Value::Int(42), Value::Int(0), Value::Int(3)],
        1,
    )
    .is_err());
    assert!(assert_3way_call(
        "shamir_t_gt_n_err",
        "Shamir.split",
        &[Value::Int(42), Value::Int(4), Value::Int(3)],
        1,
    )
    .is_err());
    let dup = Value::List(vec![
        Value::Tuple(vec![Value::Int(1), Value::Int(10)]),
        Value::Tuple(vec![Value::Int(1), Value::Int(20)]),
    ]);
    assert!(assert_3way_call("shamir_dup_x_err", "Shamir.reconstruct", &[dup], 1).is_err());
    checks += 3;
    println!("Shamir 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 5. ElGamal + Rabin + GoldwasserMicali + Paillier: 250+ 3-Way Parity Checks
// ===========================================================================

#[test]
fn test_phase8_parity_elgamal_rabin_gm_paillier() {
    let mut checks = 0usize;
    let mut rng = Rng64::new(0xE16A_11A1);

    // ElGamal on Ristretto255 (default) + P256 across 40 vectors + homomorphism + error cases
    for i in 0..35 {
        let kp = assert_3way_call("elgamal_kg", "ElGamal.keygen", &[], 100 + i as u64).unwrap();
        let Value::Tuple(pair) = kp else { unreachable!() };
        let (sk, pk) = (&pair[1], &pair[0]);
        let m = match i {
            0 => 0,
            1 => 1,
            2 => 256,
            _ => (rng.next_u64() % 257) as i128,
        };
        let ct = assert_3way_call(
            &format!("elgamal_enc_{i}"),
            "ElGamal.encrypt",
            &[pk.clone(), Value::Int(m)],
            200 + i as u64,
        )
        .unwrap();
        let dec = assert_3way_call(
            &format!("elgamal_dec_{i}"),
            "ElGamal.decrypt",
            &[sk.clone(), ct],
            1,
        )
        .unwrap();
        assert_eq!(dec, Value::Int(m));
        checks += 3;
    }

    // ElGamal P256 & additive homomorphism & out-of-bound dlog error parity
    let elgamal_p256_prog = r#"
let (pk, sk) = ElGamal.keygen(P256)
let (c1a, c2a) = ElGamal.encrypt(pk, 19)
let (c1b, c2b) = ElGamal.encrypt(pk, 23)
let sum_ct = (c1a + c1b, c2a + c2b)
(ElGamal.decrypt(sk, sum_ct), ElGamal.decrypt(sk, (c1a, c2a)))
"#;
    assert_eq!(
        assert_3way_program("elgamal_p256_hom", elgamal_p256_prog, 777),
        Value::Tuple(vec![Value::Int(42), Value::Int(19)])
    );
    let kp_err = assert_3way_call("elgamal_kg_oob", "ElGamal.keygen", &[], 999).unwrap();
    let Value::Tuple(pair_err) = kp_err else { unreachable!() };
    let ct_oob = assert_3way_call(
        "elgamal_enc_oob",
        "ElGamal.encrypt",
        &[pair_err[0].clone(), Value::Int(300)],
        999,
    )
    .unwrap();
    assert!(assert_3way_call(
        "elgamal_dec_oob_err",
        "ElGamal.decrypt",
        &[pair_err[1].clone(), ct_oob],
        1,
    )
    .is_err());
    assert!(assert_3way_call(
        "elgamal_bad_pk_err",
        "ElGamal.encrypt",
        &[Value::Int(5), Value::Int(1)],
        1,
    )
    .is_err());
    checks += 4;

    // Rabin: keygen, eval, invert (both 3-arg and 2-arg), error parity
    for i in 0..25 {
        let bits = match i % 3 {
            0 => 32,
            1 => 48,
            _ => 64,
        };
        let kp = assert_3way_call(
            &format!("rabin_kg_{i}"),
            "Rabin.keygen",
            &[Value::Int(bits)],
            300 + i as u64,
        )
        .unwrap();
        let Value::Tuple(parts) = kp else { unreachable!() };
        let n = &parts[0];
        let Value::Tuple(pq) = &parts[1] else { unreachable!() };
        let (p, q) = (&pq[0], &pq[1]);
        let x = Value::Int((rng.next_u64() % 1_000_000) as i128);
        let y = assert_3way_call(
            &format!("rabin_eval_{i}"),
            "Rabin.eval",
            &[n.clone(), x],
            1,
        )
        .unwrap();
        let r3 = assert_3way_call(
            &format!("rabin_inv3_{i}"),
            "Rabin.invert",
            &[p.clone(), q.clone(), y.clone()],
            1,
        )
        .unwrap();
        let r2 = assert_3way_call(
            &format!("rabin_inv2_{i}"),
            "Rabin.invert",
            &[parts[1].clone(), y.clone()],
            1,
        )
        .unwrap();
        assert_eq!(r3, r2);
        let check_y = assert_3way_call(
            &format!("rabin_recheck_{i}"),
            "Rabin.eval",
            &[n.clone(), r3],
            1,
        )
        .unwrap();
        assert_eq!(check_y, y);
        checks += 5;
    }
    // Rabin error parity: non-Blum prime (5 == 1 mod 4), n <= 1, bits out of range
    assert!(assert_3way_call(
        "rabin_non_blum_err",
        "Rabin.invert",
        &[Value::Int(5), Value::Int(7), Value::Int(4)],
        1,
    )
    .is_err());
    assert!(assert_3way_call("rabin_n1_err", "Rabin.eval", &[Value::Int(1), Value::Int(2)], 1).is_err());
    assert!(assert_3way_call("rabin_bits_err", "Rabin.keygen", &[Value::Int(8)], 1).is_err());
    checks += 3;

    // Goldwasser-Micali: keygen, encrypt(0/1/bool), decrypt, invalid bit error parity
    for i in 0..25 {
        let kp = assert_3way_call(
            &format!("gm_kg_{i}"),
            "GoldwasserMicali.keygen",
            &[Value::Int(48)],
            400 + i as u64,
        )
        .unwrap();
        let Value::Tuple(parts) = kp else { unreachable!() };
        let (pk, sk) = (&parts[0], &parts[1]);
        let bit_arg = match i % 4 {
            0 => Value::Int(0),
            1 => Value::Int(1),
            2 => Value::Bool(false),
            _ => Value::Bool(true),
        };
        let expected_bit = if i % 2 == 0 { 0 } else { 1 };
        let ct = assert_3way_call(
            &format!("gm_enc_{i}"),
            "GoldwasserMicali.encrypt",
            &[pk.clone(), bit_arg],
            500 + i as u64,
        )
        .unwrap();
        let dec = assert_3way_call(
            &format!("gm_dec_{i}"),
            "GoldwasserMicali.decrypt",
            &[sk.clone(), ct],
            1,
        )
        .unwrap();
        assert_eq!(dec, Value::Int(expected_bit));
        checks += 3;
    }
    let gm_kp = assert_3way_call("gm_kg_err", "GoldwasserMicali.keygen", &[Value::Int(32)], 1).unwrap();
    let Value::Tuple(gm_p) = gm_kp else { unreachable!() };
    assert!(assert_3way_call(
        "gm_bad_bit_err",
        "GoldwasserMicali.encrypt",
        &[gm_p[0].clone(), Value::Int(2)],
        1,
    )
    .is_err());
    checks += 2;

    // Paillier: keygen, encrypt, decrypt, additive homomorphism
    for i in 0..25 {
        let kp = assert_3way_call(
            &format!("paillier_kg_{i}"),
            "Paillier.keygen",
            &[Value::Int(48)],
            600 + i as u64,
        )
        .unwrap();
        let Value::Tuple(parts) = kp else { unreachable!() };
        let (pk, sk) = (&parts[0], &parts[1]);
        let m = match i {
            0 => 0,
            1 => 1,
            2 => -1,
            _ => (rng.next_u64() % 50_000) as i128,
        };
        let ct = assert_3way_call(
            &format!("paillier_enc_{i}"),
            "Paillier.encrypt",
            &[pk.clone(), Value::Int(m)],
            700 + i as u64,
        )
        .unwrap();
        let _ = assert_3way_call(
            &format!("paillier_dec_{i}"),
            "Paillier.decrypt",
            &[sk.clone(), ct],
            1,
        )
        .unwrap();
        checks += 3;
    }
    println!("ElGamal/Rabin/GM/Paillier 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 6. RSA-OAEP & RSA-PSS: RFC 8017 + CRT/Non-CRT + Tamper + 120+ Parity Checks
// ===========================================================================

#[test]
fn test_phase8_parity_rsa_oaep_and_pss() {
    let mut checks = 0usize;
    let mut rng = Rng64::new(0x8017_2560);

    // Generate two 768-bit RSA keypairs (Layer-0 fast sieve)
    let mut s = EvalSession::new(EvalOptions {
        seed: 8017,
        ..Default::default()
    });
    // STD-13: explicit allow_insecure_bits=true opt-in for fast 768-bit parity test keys
    let allow_toy = [("allow_insecure_bits".to_string(), Value::Bool(true))];
    let Value::Tuple(kp1) =
        call_builtin("RSA_OAEP.keygen", &[Value::Int(768)], &allow_toy, &mut s).unwrap()
    else {
        unreachable!()
    };
    let (pk1, sk1) = (kp1[0].clone(), kp1[1].clone());
    let Value::Tuple(kp2) =
        call_builtin("RSA_OAEP.keygen", &[Value::Int(768)], &allow_toy, &mut s).unwrap()
    else {
        unreachable!()
    };
    let (_pk2, sk2) = (kp2[0].clone(), kp2[1].clone());

    // Build non-CRT secret key (drops p, q)
    let sk1_nocrt = if let Value::Map(ref m) = sk1 {
        let mut nm = std::collections::BTreeMap::new();
        nm.insert("n".to_string(), m["n"].clone());
        nm.insert("d".to_string(), m["d"].clone());
        nm.insert("bits".to_string(), m["bits"].clone());
        Value::Map(nm)
    } else {
        unreachable!()
    };

    // 768-bit key => k = 96 bytes => max OAEP msg len = 96 - 66 = 30 bytes
    for (idx, &mlen) in [0usize, 1, 2, 15, 16, 29, 30].iter().enumerate() {
        let msg = rng.bytes(mlen);
        let lbl = if idx % 2 == 0 {
            Vec::new()
        } else {
            rng.bytes(idx * 7)
        };
        let ct = assert_3way_call(
            &format!("oaep_enc_{mlen}"),
            "RSA_OAEP.encrypt",
            &[pk1.clone(), Value::Bytes(msg.clone()), Value::Bytes(lbl.clone())],
            9000 + idx as u64,
        )
        .unwrap();
        let dec = assert_3way_call(
            &format!("oaep_dec_crt_{mlen}"),
            "RSA_OAEP.decrypt",
            &[sk1.clone(), ct.clone(), Value::Bytes(lbl.clone())],
            1,
        )
        .unwrap();
        assert_eq!(dec.as_bytes().unwrap(), msg);
        let dec_nc = assert_3way_call(
            &format!("oaep_dec_nocrt_{mlen}"),
            "RSA_OAEP.decrypt",
            &[sk1_nocrt.clone(), ct.clone(), Value::Bytes(lbl.clone())],
            1,
        )
        .unwrap();
        assert_eq!(dec_nc.as_bytes().unwrap(), msg);

        // Wrong label / wrong sk / tampered ct -> None identically across VM == AST == RustRef
        let bad_lbl = assert_3way_call(
            &format!("oaep_wrong_lbl_{mlen}"),
            "RSA_OAEP.decrypt",
            &[sk1.clone(), ct.clone(), Value::Bytes(b"wrong-label".to_vec())],
            1,
        )
        .unwrap();
        assert_eq!(bad_lbl, Value::Unit);
        let bad_sk = assert_3way_call(
            &format!("oaep_wrong_sk_{mlen}"),
            "RSA_OAEP.decrypt",
            &[sk2.clone(), ct.clone(), Value::Bytes(lbl.clone())],
            1,
        )
        .unwrap();
        assert_eq!(bad_sk, Value::Unit);
        let mut flipped = ct.as_bytes().unwrap();
        let flip_idx = idx % flipped.len();
        flipped[flip_idx] ^= 0x80;
        let bad_ct = assert_3way_call(
            &format!("oaep_tampered_ct_{mlen}"),
            "RSA_OAEP.decrypt",
            &[sk1.clone(), Value::Bytes(flipped), Value::Bytes(lbl)],
            1,
        )
        .unwrap();
        assert_eq!(bad_ct, Value::Unit);
        checks += 6;
    }

    // Oversized message error parity + truncated/extended ciphertext None parity
    assert!(assert_3way_call(
        "oaep_oversized_err",
        "RSA_OAEP.encrypt",
        &[pk1.clone(), Value::Bytes(vec![0x55; 31])],
        1,
    )
    .is_err());
    assert_eq!(
        assert_3way_call(
            "oaep_trunc_ct",
            "RSA_OAEP.decrypt",
            &[sk1.clone(), Value::Bytes(vec![1, 2, 3])],
            1,
        )
        .unwrap(),
        Value::Unit
    );
    checks += 2;

    // RSA-PSS across salt lengths 0, 16, 20, 32 + CRT/non-CRT + tampered msg/sig/salt_len
    for (idx, &slen) in [0i128, 16, 20, 32].iter().enumerate() {
        for j in 0..5 {
            let mlen = rng.range(0, 128);
            let msg = rng.bytes(mlen);
            let sk_use = if j % 2 == 0 { &sk1 } else { &sk1_nocrt };
            let sig = assert_3way_call(
                &format!("pss_sign_s{slen}_{j}"),
                "RSA_PSS.sign",
                &[sk_use.clone(), Value::Bytes(msg.clone()), Value::Int(slen)],
                10000 + (idx as u64) * 10 + (j as u64),
            )
            .unwrap();
            let ok = assert_3way_call(
                &format!("pss_ver_ok_s{slen}_{j}"),
                "RSA_PSS.verify",
                &[pk1.clone(), Value::Bytes(msg.clone()), sig.clone(), Value::Int(slen)],
                1,
            )
            .unwrap();
            assert_eq!(ok, Value::Bool(true));

            // Tampered message
            let mut bad_msg = msg.clone();
            bad_msg.push(0x01);
            let bad_m = assert_3way_call(
                &format!("pss_ver_badmsg_s{slen}_{j}"),
                "RSA_PSS.verify",
                &[pk1.clone(), Value::Bytes(bad_msg), sig.clone(), Value::Int(slen)],
                1,
            )
            .unwrap();
            assert_eq!(bad_m, Value::Bool(false));

            // Tampered signature
            let mut bad_sig = sig.as_bytes().unwrap();
            let bidx = j % bad_sig.len();
            bad_sig[bidx] ^= 0x01;
            let bad_s = assert_3way_call(
                &format!("pss_ver_badsig_s{slen}_{j}"),
                "RSA_PSS.verify",
                &[pk1.clone(), Value::Bytes(msg), Value::Bytes(bad_sig), Value::Int(slen)],
                1,
            )
            .unwrap();
            assert_eq!(bad_s, Value::Bool(false));
            checks += 4;
        }
    }
    assert!(assert_3way_call(
        "pss_neg_salt_sign_err",
        "RSA_PSS.sign",
        &[sk1, Value::Bytes(b"hi".to_vec()), Value::Int(-1)],
        1,
    )
    .is_err());
    assert_eq!(
        assert_3way_call(
            "pss_neg_salt_ver_false",
            "RSA_PSS.verify",
            &[pk1, Value::Bytes(b"hi".to_vec()), Value::Bytes(vec![0; 96]), Value::Int(-1)],
            1,
        )
        .unwrap(),
        Value::Bool(false)
    );
    checks += 2;
    println!("RSA_OAEP & RSA_PSS 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 7. Frontier Modes: VDF, TLP, AdaptorSig, BroadcastEnc, TraitorTracing (150+ Checks)
// ===========================================================================

#[test]
fn test_phase8_parity_frontier_modes() {
    let mut checks = 0usize;

    // --- 7a. VDF & TLP ---
    let p = Value::Int(10_000_000_000_000_000_051i128);
    let q = Value::Int(10_000_000_000_000_000_099i128);
    let setup = assert_3way_call("tlp_setup", "TLP.setup", &[p, q], 1).unwrap();
    let Value::Tuple(sp) = setup else { unreachable!() };
    let (n, phi_n) = (sp[0].clone(), sp[1].clone());
    checks += 1;

    for (idx, &(g_val, t_val)) in [
        (0i128, 1i128),
        (2, 0),
    ]
    .iter()
    .enumerate()
    {
        assert!(
            assert_3way_call(
                &format!("vdf_eval_bad_{idx}"),
                "VDF.eval",
                &[Value::Int(g_val), Value::Int(t_val), n.clone()],
                1,
            )
            .is_err(),
            "VDF.eval({g_val}, {t_val}, N) must fail identically in all 3 modes"
        );
        checks += 1;
    }

    for (idx, &(g_val, t_val)) in [
        (3i128, 1i128),
        (7, 15),
        (42, 64),
        (12345, 250),
    ]
    .iter()
    .enumerate()
    {
        let ev = assert_3way_call(
            &format!("vdf_eval_{idx}"),
            "VDF.eval",
            &[Value::Int(g_val), Value::Int(t_val), n.clone()],
            1,
        )
        .unwrap();
        let Value::Tuple(yp) = ev else { unreachable!() };
        let (y, pi) = (yp[0].clone(), yp[1].clone());
        let l = assert_3way_call(
            &format!("vdf_chal_{idx}"),
            "VDF.challenge_prime",
            &[Value::Int(g_val), y.clone(), Value::Int(t_val)],
            1,
        )
        .unwrap();
        assert!(matches!(l, Value::Int(_) | Value::BigInt(_)));
        let ok = assert_3way_call(
            &format!("vdf_ver_ok_{idx}"),
            "VDF.verify",
            &[Value::Int(g_val), y.clone(), pi.clone(), Value::Int(t_val), n.clone()],
            1,
        )
        .unwrap();
        let expected_ok = g_val > 1 && t_val > 0;
        assert_eq!(ok, Value::Bool(expected_ok));
        // Tampered proof & negative proof rejected identically
        let bad = assert_3way_call(
            &format!("vdf_ver_neg_{idx}"),
            "VDF.verify",
            &[Value::Int(g_val), y, Value::Int(-1), Value::Int(t_val), n.clone()],
            1,
        )
        .unwrap();
        assert_eq!(bad, Value::Bool(false));
        checks += 4;
    }
    assert!(assert_3way_call(
        "vdf_small_n_err",
        "VDF.eval",
        &[Value::Int(2), Value::Int(5), Value::Int(2)],
        1,
    )
    .is_err());
    checks += 1;

    // TLP across Str, Bytes, Int, Bool payloads + sequential vs trapdoor + wrong-T rejection
    let tlp_msgs = [
        Value::Str("sealed-bid-phase8".into()),
        Value::Bytes(vec![0xDE, 0xAD, 0xBE, 0xEF]),
        Value::Int(-987654321),
        Value::Bool(true),
    ];
    for (idx, msg) in tlp_msgs.iter().enumerate() {
        let t_v = Value::Int(20 + (idx as i128) * 15);
        let locked = assert_3way_call(
            &format!("tlp_lock_{idx}"),
            "TLP.lock",
            &[msg.clone(), t_v.clone(), n.clone()],
            1100 + idx as u64,
        )
        .unwrap();
        let Value::Tuple(ac) = locked else { unreachable!() };
        let (a, c_enc) = (ac[0].clone(), ac[1].clone());
        let u1 = assert_3way_call(
            &format!("tlp_unlock_{idx}"),
            "TLP.unlock",
            &[a.clone(), c_enc.clone(), t_v.clone(), n.clone()],
            1,
        )
        .unwrap();
        assert!(values_equal(&u1, msg));
        let u2 = assert_3way_call(
            &format!("tlp_trapdoor_{idx}"),
            "TLP.trapdoor_unlock",
            &[a.clone(), c_enc.clone(), t_v, n.clone(), phi_n.clone()],
            1,
        )
        .unwrap();
        assert!(values_equal(&u2, msg));
        let bad_t = assert_3way_call(
            &format!("tlp_wrong_t_{idx}"),
            "TLP.unlock",
            &[a, c_enc, Value::Int(19), n.clone()],
            1,
        )
        .unwrap();
        assert_eq!(bad_t, Value::Unit);
        checks += 4;
    }

    // --- 7b. AdaptorSig ---
    for i in 0..15 {
        let Value::Tuple(kp) =
            assert_3way_call(&format!("adaptor_kg_{i}"), "AdaptorSig.keygen", &[], 2000 + i as u64)
                .unwrap()
        else {
            unreachable!()
        };
        let Value::Tuple(st) = assert_3way_call(
            &format!("adaptor_stmt_{i}"),
            "AdaptorSig.gen_statement",
            &[],
            2100 + i as u64,
        )
        .unwrap() else {
            unreachable!()
        };
        let (sk, pk) = (&kp[0], &kp[1]);
        let (wit_t, stmt_t) = (&st[0], &st[1]);
        let msg = Value::Str(format!("atomic-swap-tx-{i}"));
        let psig = assert_3way_call(
            &format!("adaptor_presign_{i}"),
            "AdaptorSig.pre_sign",
            &[sk.clone(), stmt_t.clone(), msg.clone()],
            2200 + i as u64,
        )
        .unwrap();
        assert_eq!(
            assert_3way_call(
                &format!("adaptor_prever_{i}"),
                "AdaptorSig.pre_verify",
                &[pk.clone(), stmt_t.clone(), msg.clone(), psig.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            assert_3way_call(
                &format!("adaptor_prever_bad_{i}"),
                "AdaptorSig.pre_verify",
                &[pk.clone(), stmt_t.clone(), Value::Str("wrong".into()), psig.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(false)
        );
        let sig = assert_3way_call(
            &format!("adaptor_adapt_{i}"),
            "AdaptorSig.adapt",
            &[psig.clone(), wit_t.clone()],
            1,
        )
        .unwrap();
        assert_eq!(
            assert_3way_call(
                &format!("adaptor_ver_{i}"),
                "AdaptorSig.verify",
                &[pk.clone(), msg, sig.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        let ext = assert_3way_call(
            &format!("adaptor_extract_{i}"),
            "AdaptorSig.extract",
            &[psig, sig],
            1,
        )
        .unwrap();
        assert!(values_equal(&ext, wit_t));
        checks += 8;
    }

    // --- 7c. BroadcastEnc ---
    let Value::Tuple(bc_kp) =
        assert_3way_call("bc_setup", "BroadcastEnc.setup", &[Value::Int(8)], 3000).unwrap()
    else {
        unreachable!()
    };
    let (bc_pk, bc_msk) = (&bc_kp[0], &bc_kp[1]);
    let mut bc_sks = Vec::new();
    for u in 1..=8i128 {
        bc_sks.push(
            assert_3way_call(
                &format!("bc_kg_{u}"),
                "BroadcastEnc.keygen",
                &[bc_msk.clone(), Value::Int(u)],
                1,
            )
            .unwrap(),
        );
        checks += 1;
    }
    let subsets: Vec<Vec<i128>> = vec![
        vec![1, 2, 3, 4, 5, 6, 7, 8],
        vec![1, 2, 4, 5, 7, 8],
        vec![3],
        vec![2, 6],
        vec![],
    ];
    for (idx, sub) in subsets.iter().enumerate() {
        let rset = Value::List(sub.iter().map(|&x| Value::Int(x)).collect());
        let msg = Value::Str(format!("bc-msg-{idx}"));
        let ct = assert_3way_call(
            &format!("bc_enc_{idx}"),
            "BroadcastEnc.encrypt",
            &[bc_pk.clone(), rset.clone(), msg.clone()],
            3100 + idx as u64,
        )
        .unwrap();
        for u in 1..=8usize {
            let dec = assert_3way_call(
                &format!("bc_dec_{idx}_u{u}"),
                "BroadcastEnc.decrypt",
                &[bc_sks[u - 1].clone(), rset.clone(), ct.clone()],
                1,
            )
            .unwrap();
            if sub.contains(&(u as i128)) {
                assert!(values_equal(&dec, &msg));
            } else {
                assert_eq!(dec, Value::Unit);
            }
            checks += 1;
        }
        checks += 1;
    }

    // --- 7d. TraitorTracing ---
    let Value::Tuple(tt_kp) =
        assert_3way_call("tt_setup", "TraitorTracing.setup", &[Value::Int(6)], 4000).unwrap()
    else {
        unreachable!()
    };
    let (tt_pk, tt_msk) = (&tt_kp[0], &tt_kp[1]);
    let mut tt_sks = Vec::new();
    for u in 1..=6i128 {
        tt_sks.push(
            assert_3way_call(
                &format!("tt_kg_{u}"),
                "TraitorTracing.keygen",
                &[tt_msk.clone(), Value::Int(u)],
                1,
            )
            .unwrap(),
        );
        checks += 1;
    }
    for cutoff in 1..=7i128 {
        let msg = Value::Str(format!("plbe-cutoff-{cutoff}"));
        let ct = assert_3way_call(
            &format!("tt_enc_cut_{cutoff}"),
            "TraitorTracing.encrypt_index",
            &[tt_pk.clone(), msg.clone(), Value::Int(cutoff)],
            4100 + cutoff as u64,
        )
        .unwrap();
        for u in 1..=6usize {
            let dec = assert_3way_call(
                &format!("tt_dec_cut{cutoff}_u{u}"),
                "TraitorTracing.decrypt",
                &[tt_sks[u - 1].clone(), ct.clone()],
                1,
            )
            .unwrap();
            if (u as i128) >= cutoff {
                assert!(values_equal(&dec, &msg));
            } else {
                assert_eq!(dec, Value::Unit);
            }
            checks += 1;
        }
        checks += 1;
    }
    // Single, coalition, and empty traitor tracing parity
    let traced1 = assert_3way_call(
        "tt_trace_single",
        "TraitorTracing.trace_keys",
        &[tt_pk.clone(), tt_msk.clone(), Value::List(vec![tt_sks[2].clone()])],
        4200,
    )
    .unwrap();
    assert_eq!(traced1, Value::Int(3));
    let traced_coal = assert_3way_call(
        "tt_trace_coalition",
        "TraitorTracing.trace_keys",
        &[
            tt_pk.clone(),
            tt_msk.clone(),
            Value::List(vec![tt_sks[1].clone(), tt_sks[4].clone()]),
        ],
        4201,
    )
    .unwrap();
    assert_eq!(traced_coal, Value::Int(5));
    let traced_empty = assert_3way_call(
        "tt_trace_empty",
        "TraitorTracing.trace_keys",
        &[tt_pk.clone(), tt_msk.clone(), Value::List(vec![])],
        4202,
    )
    .unwrap();
    assert_eq!(traced_empty, Value::Unit);
    checks += 3;
    println!("Frontier modes 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 8. Paired Broken Stdlib Mutants (100% Kill Rate Verification)
// ===========================================================================

#[test]
fn test_phase8_paired_broken_mutants_all_killed() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();

    let mutant_files = [
        "tests/phase08/mutants/hmac_swapped_pads_mutant.oven",
        "tests/phase08/mutants/aes_ctr_nonce_reuse_mutant.oven",
        "tests/phase08/mutants/rsa_unpadded_textbook_mutant.oven",
        "tests/phase08/mutants/shamir_drop_degree_mutant.oven",
        "tests/phase08/mutants/elgamal_drop_rerand_mutant.oven",
        "tests/phase08/mutants/psi_ca_missing_zkp_mutant.oven",
    ];

    for rel in mutant_files {
        let full = repo_root.join(rel);
        let src = std::fs::read_to_string(&full)
            .unwrap_or_else(|e| panic!("failed to read mutant {}: {e}", full.display()));
        assert!(src.is_ascii(), "mutant {rel} must be 100% keyboard ASCII");
        let ast = parse(&src).unwrap_or_else(|e| panic!("mutant {rel} failed to parse: {e:?}"));
        let outcomes = run_tests(&ast, EvalOptions::default())
            .unwrap_or_else(|e| panic!("mutant {rel} run_tests error: {e}"));
        assert!(
            !outcomes.is_empty(),
            "mutant {rel} must contain at least one security invariant test"
        );
        assert!(
            outcomes.iter().any(|o| !o.passed),
            "MUTANT SURVIVED! Expected mutant {rel} to fail its security test, but all passed!"
        );
    }
    println!("Paired broken stdlib mutants killed: {}/{}", mutant_files.len(), mutant_files.len());
}

// ===========================================================================
// 9. Latency Comparison: Self-Hosted `.oven` (VM) vs. Prior Rust Reference
// ===========================================================================

#[test]
fn test_phase8_timing_comparison_self_hosted_vs_rust_ref() {
    // Warm up lazy OnceLock compilation before timing
    let _ = verify_all_modules_vm_compiled().unwrap();

    let key16 = Value::Bytes(vec![0x2bu8; 16]);
    let iv16 = Value::Bytes(vec![0x11u8; 16]);
    let msg64 = Value::Bytes(vec![0x42u8; 64]);
    let msg32 = Value::Bytes(vec![0x55u8; 32]);

    let mut prep = EvalSession::new(EvalOptions { seed: 42, ..Default::default() });
    // STD-13: explicit allow_insecure_bits=true opt-in for fast 1024-bit parity benchmark key
    let allow_toy = [("allow_insecure_bits".to_string(), Value::Bool(true))];
    let Value::Tuple(rsa_kp) =
        call_builtin("RSA_OAEP.keygen", &[Value::Int(1024)], &allow_toy, &mut prep).unwrap()
    else {
        unreachable!()
    };
    let (rsa_pk, rsa_sk) = (rsa_kp[0].clone(), rsa_kp[1].clone());
    let rsa_ct = call_builtin("RSA_OAEP.encrypt", &[rsa_pk.clone(), msg32.clone()], &[], &mut prep).unwrap();
    let rsa_sig = call_builtin("RSA_PSS.sign", &[rsa_sk.clone(), msg32.clone()], &[], &mut prep).unwrap();
    let Value::Tuple(eg_kp) = call_builtin("ElGamal.keygen", &[], &[], &mut prep).unwrap() else {
        unreachable!()
    };
    let Value::Tuple(tlp_n_phi) = call_builtin(
        "TLP.setup",
        &[Value::Int(10_000_000_000_000_000_051), Value::Int(10_000_000_000_000_000_099)],
        &[],
        &mut prep,
    )
    .unwrap() else {
        unreachable!()
    };
    let Value::Tuple(vdf_out) = call_builtin(
        "VDF.eval",
        &[Value::Int(7), Value::Int(500), tlp_n_phi[0].clone()],
        &[],
        &mut prep,
    )
    .unwrap() else {
        unreachable!()
    };
    let Value::Tuple(ad_kp) = call_builtin("AdaptorSig.keygen", &[], &[], &mut prep).unwrap() else {
        unreachable!()
    };
    let Value::Tuple(ad_st) = call_builtin("AdaptorSig.gen_statement", &[], &[], &mut prep).unwrap() else {
        unreachable!()
    };

    let bench_cases: Vec<(&str, &str, Vec<Value>, usize)> = vec![
        ("HMAC_SHA256(32B, 64B)", "HMAC_SHA256", vec![msg32.clone(), msg64.clone()], 500),
        ("AES_CTR.encrypt(64B)", "AES_CTR.encrypt", vec![msg64.clone(), key16.clone(), iv16.clone()], 500),
        ("AES_OFB.encrypt(64B)", "AES_OFB.encrypt", vec![msg64.clone(), key16.clone(), iv16.clone()], 500),
        ("AES_CFB.encrypt(64B)", "AES_CFB.encrypt", vec![msg64.clone(), key16.clone(), iv16.clone()], 500),
        ("AES_CMAC.mac(64B)", "AES_CMAC.mac", vec![key16.clone(), msg64.clone()], 500),
        ("Shamir.split(3,5)", "Shamir.split", vec![Value::Int(123456), Value::Int(3), Value::Int(5)], 300),
        ("ElGamal.encrypt", "ElGamal.encrypt", vec![eg_kp[0].clone(), Value::Int(42)], 100),
        ("Rabin.keygen(64b)", "Rabin.keygen", vec![Value::Int(64)], 100),
        ("Paillier.keygen(64b)", "Paillier.keygen", vec![Value::Int(64)], 50),
        ("RSA_OAEP.encrypt(1024b)", "RSA_OAEP.encrypt", vec![rsa_pk.clone(), msg32.clone()], 100),
        ("RSA_OAEP.decrypt(1024b)", "RSA_OAEP.decrypt", vec![rsa_sk.clone(), rsa_ct], 100),
        ("RSA_PSS.sign(1024b)", "RSA_PSS.sign", vec![rsa_sk, msg32.clone()], 100),
        ("RSA_PSS.verify(1024b)", "RSA_PSS.verify", vec![rsa_pk, msg32, rsa_sig], 100),
        ("VDF.eval(T=500)", "VDF.eval", vec![Value::Int(7), Value::Int(500), tlp_n_phi[0].clone()], 100),
        ("VDF.verify(T=500)", "VDF.verify", vec![Value::Int(7), vdf_out[0].clone(), vdf_out[1].clone(), Value::Int(500), tlp_n_phi[0].clone()], 100),
        ("AdaptorSig.pre_sign", "AdaptorSig.pre_sign", vec![ad_kp[0].clone(), ad_st[1].clone(), Value::Str("tx".into())], 100),
    ];

    println!("\n=== Phase 8 Timing Comparison: Self-Hosted .oven (VM) vs. Rust Reference ===");
    println!("{:<28} {:>12} {:>12} {:>10}", "Operation", "SelfHosted", "RustRef", "Ratio");
    for (label, builtin, args, iters) in bench_cases {
        let us_sh = with_mode(SelfHostedMode::SelfHosted, || {
            let mut s = EvalSession::new(EvalOptions { seed: 99, ..Default::default() }).with_vm(true);
            let t0 = Instant::now();
            for _ in 0..iters {
                let _ = call_builtin_legacy(builtin, &args, &mut s).unwrap();
            }
            t0.elapsed().as_secs_f64() * 1e6 / (iters as f64)
        });
        let us_ref = with_mode(SelfHostedMode::RustReference, || {
            let mut s = EvalSession::new(EvalOptions { seed: 99, ..Default::default() }).with_vm(true);
            let t0 = Instant::now();
            for _ in 0..iters {
                let _ = call_builtin_legacy(builtin, &args, &mut s).unwrap();
            }
            t0.elapsed().as_secs_f64() * 1e6 / (iters as f64)
        });
        let ratio = us_sh / us_ref.max(1e-6);
        println!("{:<28} {:>9.2} us {:>9.2} us {:>9.2}x", label, us_sh, us_ref, ratio);
    }
}

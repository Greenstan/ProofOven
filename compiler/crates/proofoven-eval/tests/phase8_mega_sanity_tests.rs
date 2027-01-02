#![forbid(unsafe_code)]

//! Phase 8 Mega-Sanity, 10,000+ Randomized Differential Parity, 8-Thread Concurrency
//! & 500+ Error-Semantics Stress Suite.
//!
//! Verifies:
//! 1. **10,000+ Randomized Differential Parity Checks** (`Self-Hosted .oven VM == Prior Rust Reference`)
//!    across all 17 self-hosted stdlib primitives (`HMAC_SHA256`, `AES_CTR`, `AES_OFB`, `AES_CFB`,
//!    `AES_CMAC`, `Shamir`, `ElGamal`, `Rabin`, `GoldwasserMicali`, `Paillier`, `RSA_OAEP`,
//!    `RSA_PSS`, `VDF`, `TLP`, `AdaptorSig`, `BroadcastEnc`, `TraitorTracing`), covering wide input
//!    lengths, boundary scalars, 128-bit counter wraparound, CRT/non-CRT paths, and adversarial tampering.
//! 2. **8-Thread Concurrency & Cross-Thread Determinism Stress**:
//!    Spawns 8 OS threads (`std::thread::scope`) concurrently executing all 8 self-hosted `.oven`
//!    stdlib modules with both distinct deterministic seeds and identical seeds across threads,
//!    asserting **0 panics, 0 race conditions, and bit-exact cross-thread deterministic reproducibility**
//!    (proving the thread-local `EvalSession` pool never leaks state or corrupts RNG across calls!).
//! 3. **500+ Error-Semantics Parity Stress**:
//!    Runs 500+ deliberately malformed calls (bad key lengths, bad IV sizes, tampered/truncated tags,
//!    invalid share counts, duplicate x-coords, truncated ciphertexts, bad OAEP/PSS padding, wrong
//!    moduli/salts/arities) verifying both backends reject 500+/500+ identically!

use proofoven_eval::stdlib::self_hosted::{
    list_self_hosted_modules, verify_all_modules_vm_compiled, with_mode, SelfHostedMode,
};
use proofoven_eval::stdlib::{call_builtin, values_equal};
use proofoven_eval::{roast_file, EvalOptions, EvalSession, Value};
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
use std::collections::BTreeMap;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Deterministic xorshift64 PRNG & Parity Helpers
// ---------------------------------------------------------------------------

struct Rng64(u64);

impl Rng64 {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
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

/// Compare `SelfHosted(VM)` vs `RustReference` on a single builtin call with identical RNG seed.
fn assert_vm_vs_ref(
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
    let res_ref = with_mode(SelfHostedMode::RustReference, || {
        let mut s = EvalSession::new(opts).with_vm(true);
        call_builtin_legacy(builtin, args, &mut s)
    });

    match (&res_vm, &res_ref) {
        (Ok(v_vm), Ok(v_ref)) => {
            assert!(
                values_equal(v_vm, v_ref),
                "[{label}] {builtin}: SelfHosted(VM) != RustRef\n  VM : {v_vm:?}\n  Ref: {v_ref:?}"
            );
        }
        (Err(_), Err(_)) => {}
        _ => {
            panic!(
                "[{label}] {builtin}: Ok/Err divergence!\n  VM : {res_vm:?}\n  Ref: {res_ref:?}"
            );
        }
    }
    res_vm
}

/// Assert that BOTH `SelfHosted(VM)` and `RustReference` reject a malformed call identically:
/// either BOTH return `Err(_)`, or BOTH return the exact same canonical rejection sentinel
/// (`Value::Bool(false)` or `Value::Unit`).
fn assert_both_reject(label: &str, builtin: &str, args: &[Value], seed: u64) {
    let opts = EvalOptions {
        seed,
        ..Default::default()
    };
    let res_vm = with_mode(SelfHostedMode::SelfHosted, || {
        let mut s = EvalSession::new(opts.clone()).with_vm(true);
        call_builtin_legacy(builtin, args, &mut s)
    });
    let res_ref = with_mode(SelfHostedMode::RustReference, || {
        let mut s = EvalSession::new(opts).with_vm(true);
        call_builtin_legacy(builtin, args, &mut s)
    });

    match (&res_vm, &res_ref) {
        (Err(_), Err(_)) => {}
        (Ok(Value::Bool(false)), Ok(Value::Bool(false))) => {}
        (Ok(Value::Unit), Ok(Value::Unit)) => {}
        _ => {
            panic!(
                "[{label}] {builtin}: expected BOTH backends to reject malformed input!\n  VM : {res_vm:?}\n  Ref: {res_ref:?}"
            );
        }
    }
}

fn make_nocrt_sk(sk: &Value) -> Value {
    if let Value::Map(m) = sk {
        let mut nm = BTreeMap::new();
        nm.insert("n".to_string(), m["n"].clone());
        nm.insert("d".to_string(), m["d"].clone());
        nm.insert("bits".to_string(), m["bits"].clone());
        Value::Map(nm)
    } else {
        panic!("expected RSA secret key map")
    }
}

// ===========================================================================
// 1. 10,000+ Randomized Differential Parity Checks Across ALL 17 Primitives
// ===========================================================================

#[test]
fn mega_sanity_10000_plus_randomized_differential_parity() {
    let t0 = Instant::now();
    let _ = verify_all_modules_vm_compiled().expect("all 8 embedded modules must compile to VM");

    let mut rng = Rng64::new(0x5072_6F6F_6638_0001);
    let mut total_checks = 0usize;

    // 1) HMAC_SHA256 — 1,600 randomized & boundary checks (keys 0..256B, msgs 0..384B)
    let mut c_hmac = 0usize;
    let boundary_lens = [0usize, 1, 15, 16, 31, 32, 55, 56, 63, 64, 65, 127, 128, 129, 192];
    for &kl in &boundary_lens {
        for &ml in &boundary_lens {
            let k = rng.bytes(kl);
            let m = rng.bytes(ml);
            let out = assert_vm_vs_ref(
                &format!("hmac_b_{kl}_{ml}"),
                "HMAC_SHA256",
                &[Value::Bytes(k), Value::Bytes(m)],
                c_hmac as u64,
            )
            .unwrap();
            assert_eq!(out.as_bytes().unwrap().len(), 32);
            c_hmac += 1;
        }
    }
    while c_hmac < 1600 {
        let kl = rng.range(0, 260);
        let ml = rng.range(0, 384);
        let k = rng.bytes(kl);
        let m = rng.bytes(ml);
        assert_vm_vs_ref(
            &format!("hmac_r_{c_hmac}"),
            "HMAC_SHA256",
            &[Value::Bytes(k), Value::Bytes(m)],
            c_hmac as u64,
        )
        .unwrap();
        c_hmac += 1;
    }
    total_checks += c_hmac;

    // 2) AES_CTR — 1,200 checks (600 enc + 600 dec, incl. 128-bit counter wraparound)
    let mut c_ctr = 0usize;
    for i in 0..600 {
        let key = rng.bytes(16);
        let iv = if i < 20 {
            // Force 128-bit counter wraparound across 0xffff...fffe -> 0xffff...ffff -> 0x0000...0000
            let mut w = vec![0xffu8; 16];
            w[15] = 0xffu8.wrapping_sub((i % 5) as u8);
            w
        } else {
            rng.bytes(16)
        };
        let mlen = if i < 32 { i * 3 } else { rng.range(0, 192) };
        let msg = rng.bytes(mlen);
        let ct = assert_vm_vs_ref(
            &format!("aes_ctr_enc_{i}"),
            "AES_CTR.encrypt",
            &[
                Value::Bytes(msg.clone()),
                Value::Bytes(key.clone()),
                Value::Bytes(iv.clone()),
            ],
            i as u64,
        )
        .unwrap();
        let dec = assert_vm_vs_ref(
            &format!("aes_ctr_dec_{i}"),
            "AES_CTR.decrypt",
            &[ct, Value::Bytes(key), Value::Bytes(iv)],
            i as u64,
        )
        .unwrap();
        assert_eq!(dec.as_bytes().unwrap(), msg);
        c_ctr += 2;
    }
    total_checks += c_ctr;

    // 3) AES_OFB — 1,200 checks (600 enc + 600 dec)
    let mut c_ofb = 0usize;
    for i in 0..600 {
        let key = rng.bytes(16);
        let iv = rng.bytes(16);
        let mlen = if i < 32 { i * 2 } else { rng.range(0, 192) };
        let msg = rng.bytes(mlen);
        let ct = assert_vm_vs_ref(
            &format!("aes_ofb_enc_{i}"),
            "AES_OFB.encrypt",
            &[
                Value::Bytes(msg.clone()),
                Value::Bytes(key.clone()),
                Value::Bytes(iv.clone()),
            ],
            i as u64,
        )
        .unwrap();
        let dec = assert_vm_vs_ref(
            &format!("aes_ofb_dec_{i}"),
            "AES_OFB.decrypt",
            &[ct, Value::Bytes(key), Value::Bytes(iv)],
            i as u64,
        )
        .unwrap();
        assert_eq!(dec.as_bytes().unwrap(), msg);
        c_ofb += 2;
    }
    total_checks += c_ofb;

    // 4) AES_CFB — 1,200 checks (600 enc + 600 dec)
    let mut c_cfb = 0usize;
    for i in 0..600 {
        let key = rng.bytes(16);
        let iv = rng.bytes(16);
        let mlen = if i < 32 { i * 2 } else { rng.range(0, 192) };
        let msg = rng.bytes(mlen);
        let ct = assert_vm_vs_ref(
            &format!("aes_cfb_enc_{i}"),
            "AES_CFB.encrypt",
            &[
                Value::Bytes(msg.clone()),
                Value::Bytes(key.clone()),
                Value::Bytes(iv.clone()),
            ],
            i as u64,
        )
        .unwrap();
        let dec = assert_vm_vs_ref(
            &format!("aes_cfb_dec_{i}"),
            "AES_CFB.decrypt",
            &[ct, Value::Bytes(key), Value::Bytes(iv)],
            i as u64,
        )
        .unwrap();
        assert_eq!(dec.as_bytes().unwrap(), msg);
        c_cfb += 2;
    }
    total_checks += c_cfb;

    // 5) AES_CMAC — 1,200 checks (400 mac + 400 verify-valid + 400 verify-tampered)
    let mut c_cmac = 0usize;
    for i in 0..400 {
        let key = rng.bytes(16);
        let mlen = if i < 34 { i } else { rng.range(0, 192) };
        let msg = rng.bytes(mlen);
        let tag = assert_vm_vs_ref(
            &format!("aes_cmac_mac_{i}"),
            "AES_CMAC.mac",
            &[Value::Bytes(key.clone()), Value::Bytes(msg.clone())],
            i as u64,
        )
        .unwrap();
        let ok = assert_vm_vs_ref(
            &format!("aes_cmac_ver_ok_{i}"),
            "AES_CMAC.verify",
            &[Value::Bytes(key.clone()), Value::Bytes(msg.clone()), tag.clone()],
            i as u64,
        )
        .unwrap();
        assert_eq!(ok, Value::Bool(true));

        let mut bad_tag = tag.as_bytes().unwrap();
        bad_tag[i % 16] ^= 1u8 << (i % 8);
        let bad = assert_vm_vs_ref(
            &format!("aes_cmac_ver_bad_{i}"),
            "AES_CMAC.verify",
            &[Value::Bytes(key), Value::Bytes(msg), Value::Bytes(bad_tag)],
            i as u64,
        )
        .unwrap();
        assert_eq!(bad, Value::Bool(false));
        c_cmac += 3;
    }
    total_checks += c_cmac;

    // 6) Shamir — 1,000 checks (split + reconstruct + sub-threshold across primes & boundary scalars)
    let mut c_shamir = 0usize;
    let small_p = Value::Int(1_000_000_007);
    let boundary_secrets = [0i128, 1, 2, -1, -42, 1_000_000_006, 1_000_000_007, 1_000_000_008];
    for i in 0..400 {
        let use_small = i % 2 == 0;
        let sec = if i < boundary_secrets.len() {
            boundary_secrets[i]
        } else {
            (rng.next_u64() as i128) - (1i128 << 61)
        };
        let n = rng.range(2, 8) as i128;
        let t = rng.range(1, (n as usize) + 1) as i128;
        let split_args = if use_small {
            vec![Value::Int(sec), Value::Int(t), Value::Int(n), small_p.clone()]
        } else {
            vec![Value::Int(sec), Value::Int(t), Value::Int(n)]
        };
        let shares = assert_vm_vs_ref(
            &format!("shamir_split_{i}"),
            "Shamir.split",
            &split_args,
            10_000 + i as u64,
        )
        .unwrap();
        c_shamir += 1;
        let Value::List(all_shares) = shares else {
            unreachable!()
        };
        let mut sub: Vec<Value> = all_shares[(n - t) as usize..].to_vec();
        if i % 3 == 0 {
            sub.reverse();
        }
        let rec_args = if use_small {
            vec![Value::List(sub), small_p.clone()]
        } else {
            vec![Value::List(sub)]
        };
        let rec = assert_vm_vs_ref(
            &format!("shamir_rec_{i}"),
            "Shamir.reconstruct",
            &rec_args,
            1,
        )
        .unwrap();
        if use_small {
            assert_eq!(rec, Value::Int(sec.rem_euclid(1_000_000_007)));
        }
        c_shamir += 1;
        if t > 1 && c_shamir < 1000 {
            let short = all_shares[..(t as usize - 1)].to_vec();
            let short_args = if use_small {
                vec![Value::List(short), small_p.clone()]
            } else {
                vec![Value::List(short)]
            };
            let _ = assert_vm_vs_ref(
                &format!("shamir_sub_{i}"),
                "Shamir.reconstruct",
                &short_args,
                1,
            )
            .unwrap();
            c_shamir += 1;
        }
    }
    total_checks += c_shamir;

    // 7) ElGamal — 450 checks (150 keygen + 150 encrypt + 150 decrypt across boundary scalars 0..256)
    let mut c_elgamal = 0usize;
    for i in 0..150 {
        let kp = assert_vm_vs_ref(
            &format!("elgamal_kg_{i}"),
            "ElGamal.keygen",
            &[],
            20_000 + i as u64,
        )
        .unwrap();
        let Value::Tuple(pair) = kp else {
            unreachable!()
        };
        let m = match i {
            0 => 0,
            1 => 1,
            2 => 255,
            3 => 256,
            _ => (rng.next_u64() % 257) as i128,
        };
        let ct = assert_vm_vs_ref(
            &format!("elgamal_enc_{i}"),
            "ElGamal.encrypt",
            &[pair[0].clone(), Value::Int(m)],
            21_000 + i as u64,
        )
        .unwrap();
        let dec = assert_vm_vs_ref(
            &format!("elgamal_dec_{i}"),
            "ElGamal.decrypt",
            &[pair[1].clone(), ct],
            1,
        )
        .unwrap();
        assert_eq!(dec, Value::Int(m));
        c_elgamal += 3;
    }
    total_checks += c_elgamal;

    // 8) Rabin — 400 checks (100 keygen + 100 eval + 100 invert3 + 100 invert2)
    let mut c_rabin = 0usize;
    for i in 0..100 {
        let bits = match i % 3 {
            0 => 32,
            1 => 48,
            _ => 64,
        };
        let kp = assert_vm_vs_ref(
            &format!("rabin_kg_{i}"),
            "Rabin.keygen",
            &[Value::Int(bits)],
            30_000 + i as u64,
        )
        .unwrap();
        let Value::Tuple(parts) = kp else {
            unreachable!()
        };
        let n = &parts[0];
        let Value::Tuple(pq) = &parts[1] else {
            unreachable!()
        };
        let x = Value::Int(if i == 0 {
            0
        } else if i == 1 {
            1
        } else {
            (rng.next_u64() % 10_000_000) as i128
        });
        let y = assert_vm_vs_ref(&format!("rabin_eval_{i}"), "Rabin.eval", &[n.clone(), x], 1)
            .unwrap();
        let r3 = assert_vm_vs_ref(
            &format!("rabin_inv3_{i}"),
            "Rabin.invert",
            &[pq[0].clone(), pq[1].clone(), y.clone()],
            1,
        )
        .unwrap();
        let r2 = assert_vm_vs_ref(
            &format!("rabin_inv2_{i}"),
            "Rabin.invert",
            &[parts[1].clone(), y],
            1,
        )
        .unwrap();
        assert!(values_equal(&r3, &r2));
        c_rabin += 4;
    }
    total_checks += c_rabin;

    // 9) GoldwasserMicali — 450 checks (150 keygen + 150 encrypt + 150 decrypt)
    let mut c_gm = 0usize;
    for i in 0..150 {
        let kp = assert_vm_vs_ref(
            &format!("gm_kg_{i}"),
            "GoldwasserMicali.keygen",
            &[Value::Int(if i % 2 == 0 { 32 } else { 48 })],
            40_000 + i as u64,
        )
        .unwrap();
        let Value::Tuple(parts) = kp else {
            unreachable!()
        };
        let (bit_val, exp) = match i % 4 {
            0 => (Value::Int(0), 0),
            1 => (Value::Int(1), 1),
            2 => (Value::Bool(false), 0),
            _ => (Value::Bool(true), 1),
        };
        let ct = assert_vm_vs_ref(
            &format!("gm_enc_{i}"),
            "GoldwasserMicali.encrypt",
            &[parts[0].clone(), bit_val],
            41_000 + i as u64,
        )
        .unwrap();
        let dec = assert_vm_vs_ref(
            &format!("gm_dec_{i}"),
            "GoldwasserMicali.decrypt",
            &[parts[1].clone(), ct],
            1,
        )
        .unwrap();
        assert_eq!(dec, Value::Int(exp));
        c_gm += 3;
    }
    total_checks += c_gm;

    // 10) Paillier — 450 checks (150 keygen + 150 encrypt + 150 decrypt)
    let mut c_paillier = 0usize;
    for i in 0..150 {
        let kp = assert_vm_vs_ref(
            &format!("paillier_kg_{i}"),
            "Paillier.keygen",
            &[Value::Int(if i % 2 == 0 { 32 } else { 48 })],
            50_000 + i as u64,
        )
        .unwrap();
        let Value::Tuple(parts) = kp else {
            unreachable!()
        };
        let m = match i {
            0 => 0,
            1 => 1,
            2 => -1,
            _ => (rng.next_u64() % 100_000) as i128,
        };
        let ct = assert_vm_vs_ref(
            &format!("paillier_enc_{i}"),
            "Paillier.encrypt",
            &[parts[0].clone(), Value::Int(m)],
            51_000 + i as u64,
        )
        .unwrap();
        let _ = assert_vm_vs_ref(
            &format!("paillier_dec_{i}"),
            "Paillier.decrypt",
            &[parts[1].clone(), ct],
            1,
        )
        .unwrap();
        c_paillier += 3;
    }
    total_checks += c_paillier;

    // 11 & 12) RSA_OAEP (480 checks) & RSA_PSS (480 checks) using pre-generated 768-bit keys
    let mut prep = EvalSession::new(EvalOptions {
        seed: 8017_2026,
        ..Default::default()
    });
    // STD-13: explicit allow_insecure_bits=true opt-in for fast 768-bit parity test keys
    let allow_toy = [("allow_insecure_bits".to_string(), Value::Bool(true))];
    let Value::Tuple(kp1) =
        call_builtin("RSA_OAEP.keygen", &[Value::Int(768)], &allow_toy, &mut prep).unwrap()
    else {
        unreachable!()
    };
    let Value::Tuple(kp2) =
        call_builtin("RSA_OAEP.keygen", &[Value::Int(768)], &allow_toy, &mut prep).unwrap()
    else {
        unreachable!()
    };
    let (pk1, sk1) = (kp1[0].clone(), kp1[1].clone());
    let sk1_nocrt = make_nocrt_sk(&sk1);
    let sk2 = kp2[1].clone();

    let mut c_oaep = 0usize;
    for i in 0..80 {
        let mlen = if i <= 30 { i } else { rng.range(0, 31) };
        let msg = rng.bytes(mlen);
        let lbl = if i % 3 == 0 {
            Vec::new()
        } else {
            let llen = rng.range(1, 32);
            rng.bytes(llen)
        };
        let ct = assert_vm_vs_ref(
            &format!("oaep_enc_{i}"),
            "RSA_OAEP.encrypt",
            &[pk1.clone(), Value::Bytes(msg.clone()), Value::Bytes(lbl.clone())],
            60_000 + i as u64,
        )
        .unwrap();
        let dec = assert_vm_vs_ref(
            &format!("oaep_dec_crt_{i}"),
            "RSA_OAEP.decrypt",
            &[sk1.clone(), ct.clone(), Value::Bytes(lbl.clone())],
            1,
        )
        .unwrap();
        assert_eq!(dec.as_bytes().unwrap(), msg);
        let dec_nc = assert_vm_vs_ref(
            &format!("oaep_dec_nocrt_{i}"),
            "RSA_OAEP.decrypt",
            &[sk1_nocrt.clone(), ct.clone(), Value::Bytes(lbl.clone())],
            1,
        )
        .unwrap();
        assert_eq!(dec_nc.as_bytes().unwrap(), msg);

        // Tampered ciphertext, wrong label, wrong key -> all return Unit identically
        let mut flipped = ct.as_bytes().unwrap();
        let fidx = i % flipped.len();
        flipped[fidx] ^= 1u8 << (i % 8);
        assert_eq!(
            assert_vm_vs_ref(
                &format!("oaep_tamper_ct_{i}"),
                "RSA_OAEP.decrypt",
                &[sk1.clone(), Value::Bytes(flipped), Value::Bytes(lbl.clone())],
                1,
            )
            .unwrap(),
            Value::Unit
        );
        assert_eq!(
            assert_vm_vs_ref(
                &format!("oaep_wrong_lbl_{i}"),
                "RSA_OAEP.decrypt",
                &[sk1.clone(), ct.clone(), Value::Bytes(b"tampered-label".to_vec())],
                1,
            )
            .unwrap(),
            Value::Unit
        );
        assert_eq!(
            assert_vm_vs_ref(
                &format!("oaep_wrong_sk_{i}"),
                "RSA_OAEP.decrypt",
                &[sk2.clone(), ct, Value::Bytes(lbl)],
                1,
            )
            .unwrap(),
            Value::Unit
        );
        c_oaep += 6;
    }
    total_checks += c_oaep;

    let mut c_pss = 0usize;
    let salt_lens = [0i128, 8, 16, 20, 32];
    for i in 0..120 {
        let slen = salt_lens[i % salt_lens.len()];
        let mlen = rng.range(0, 160);
        let msg = rng.bytes(mlen);
        let sk_use = if i % 2 == 0 { &sk1 } else { &sk1_nocrt };
        let sig = assert_vm_vs_ref(
            &format!("pss_sign_{i}"),
            "RSA_PSS.sign",
            &[sk_use.clone(), Value::Bytes(msg.clone()), Value::Int(slen)],
            70_000 + i as u64,
        )
        .unwrap();
        assert_eq!(
            assert_vm_vs_ref(
                &format!("pss_ver_ok_{i}"),
                "RSA_PSS.verify",
                &[pk1.clone(), Value::Bytes(msg.clone()), sig.clone(), Value::Int(slen)],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        let mut bad_msg = msg.clone();
        bad_msg.push(0xA5);
        assert_eq!(
            assert_vm_vs_ref(
                &format!("pss_ver_badmsg_{i}"),
                "RSA_PSS.verify",
                &[pk1.clone(), Value::Bytes(bad_msg), sig.clone(), Value::Int(slen)],
                1,
            )
            .unwrap(),
            Value::Bool(false)
        );
        let mut bad_sig = sig.as_bytes().unwrap();
        let bidx = i % bad_sig.len();
        bad_sig[bidx] ^= 0x01;
        assert_eq!(
            assert_vm_vs_ref(
                &format!("pss_ver_badsig_{i}"),
                "RSA_PSS.verify",
                &[pk1.clone(), Value::Bytes(msg), Value::Bytes(bad_sig), Value::Int(slen)],
                1,
            )
            .unwrap(),
            Value::Bool(false)
        );
        c_pss += 4;
    }
    total_checks += c_pss;

    // 13) VDF — 320 checks (80 x [eval, challenge_prime, verify_ok, verify_tampered])
    let mut c_vdf = 0usize;
    let p_vdf = Value::Int(10_000_000_000_000_000_051i128);
    let q_vdf = Value::Int(10_000_000_000_000_000_099i128);
    let Value::Tuple(sp) =
        assert_vm_vs_ref("tlp_setup_base", "TLP.setup", &[p_vdf, q_vdf], 1).unwrap()
    else {
        unreachable!()
    };
    let (n_vdf, phi_vdf) = (sp[0].clone(), sp[1].clone());
    for i in 0..80 {
        let g = Value::Int(2 + (rng.next_u64() % 100_000) as i128);
        let t = Value::Int(if i < 5 {
            (i + 1) as i128
        } else {
            (rng.range(1, 65)) as i128
        });
        let Value::Tuple(yp) = assert_vm_vs_ref(
            &format!("vdf_eval_{i}"),
            "VDF.eval",
            &[g.clone(), t.clone(), n_vdf.clone()],
            1,
        )
        .unwrap()
        else {
            unreachable!()
        };
        let _ = assert_vm_vs_ref(
            &format!("vdf_chal_{i}"),
            "VDF.challenge_prime",
            &[g.clone(), yp[0].clone(), t.clone()],
            1,
        )
        .unwrap();
        assert_eq!(
            assert_vm_vs_ref(
                &format!("vdf_ver_ok_{i}"),
                "VDF.verify",
                &[g.clone(), yp[0].clone(), yp[1].clone(), t.clone(), n_vdf.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            assert_vm_vs_ref(
                &format!("vdf_ver_bad_{i}"),
                "VDF.verify",
                &[g, yp[0].clone(), Value::Int(-1), t, n_vdf.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(false)
        );
        c_vdf += 4;
    }
    // DEEP-EVAL-03: t == 0 and g <= 1 must reject identically in both VM and RustReference.
    assert_eq!(
        assert_vm_vs_ref(
            "vdf_ver_t0",
            "VDF.verify",
            &[Value::Int(7), Value::Int(49), Value::Int(1), Value::Int(0), n_vdf.clone()],
            1,
        )
        .unwrap(),
        Value::Bool(false)
    );
    assert_eq!(
        assert_vm_vs_ref(
            "vdf_ver_g1",
            "VDF.verify",
            &[Value::Int(1), Value::Int(1), Value::Int(1), Value::Int(5), n_vdf.clone()],
            1,
        )
        .unwrap(),
        Value::Bool(false)
    );
    c_vdf += 2;
    total_checks += c_vdf;

    // 14) TLP — 260 checks (65 x [lock, unlock, trapdoor_unlock, wrong-T])
    let mut c_tlp = 1usize; // includes TLP.setup above
    for i in 0..65 {
        let msg = match i % 4 {
            0 => Value::Str(format!("tlp-payload-{i}")),
            1 => {
                let blen = rng.range(0, 48);
                Value::Bytes(rng.bytes(blen))
            }
            2 => Value::Int((rng.next_u64() as i128) - (1i128 << 50)),
            _ => Value::Bool(i % 8 == 3),
        };
        let t_val = Value::Int(10 + (i % 30) as i128);
        let Value::Tuple(ac) = assert_vm_vs_ref(
            &format!("tlp_lock_{i}"),
            "TLP.lock",
            &[msg.clone(), t_val.clone(), n_vdf.clone()],
            80_000 + i as u64,
        )
        .unwrap()
        else {
            unreachable!()
        };
        let u1 = assert_vm_vs_ref(
            &format!("tlp_unlock_{i}"),
            "TLP.unlock",
            &[ac[0].clone(), ac[1].clone(), t_val.clone(), n_vdf.clone()],
            1,
        )
        .unwrap();
        assert!(values_equal(&u1, &msg));
        let u2 = assert_vm_vs_ref(
            &format!("tlp_trap_{i}"),
            "TLP.trapdoor_unlock",
            &[
                ac[0].clone(),
                ac[1].clone(),
                t_val,
                n_vdf.clone(),
                phi_vdf.clone(),
            ],
            1,
        )
        .unwrap();
        assert!(values_equal(&u2, &msg));
        assert_eq!(
            assert_vm_vs_ref(
                &format!("tlp_bad_t_{i}"),
                "TLP.unlock",
                &[ac[0].clone(), ac[1].clone(), Value::Int(5), n_vdf.clone()],
                1,
            )
            .unwrap(),
            Value::Unit
        );
        c_tlp += 4;
    }
    total_checks += c_tlp;

    // 15) AdaptorSig — 320 checks (40 full 8-step lifecycles)
    let mut c_adaptor = 0usize;
    for i in 0..40 {
        let Value::Tuple(kp) = assert_vm_vs_ref(
            &format!("ad_kg_{i}"),
            "AdaptorSig.keygen",
            &[],
            90_000 + i as u64,
        )
        .unwrap()
        else {
            unreachable!()
        };
        let Value::Tuple(st) = assert_vm_vs_ref(
            &format!("ad_st_{i}"),
            "AdaptorSig.gen_statement",
            &[],
            91_000 + i as u64,
        )
        .unwrap()
        else {
            unreachable!()
        };
        let msg = Value::Str(format!("adaptor-swap-{i}"));
        let psig = assert_vm_vs_ref(
            &format!("ad_ps_{i}"),
            "AdaptorSig.pre_sign",
            &[kp[0].clone(), st[1].clone(), msg.clone()],
            92_000 + i as u64,
        )
        .unwrap();
        assert_eq!(
            assert_vm_vs_ref(
                &format!("ad_pv_{i}"),
                "AdaptorSig.pre_verify",
                &[kp[1].clone(), st[1].clone(), msg.clone(), psig.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            assert_vm_vs_ref(
                &format!("ad_pv_bad_{i}"),
                "AdaptorSig.pre_verify",
                &[kp[1].clone(), st[1].clone(), Value::Str("forged".into()), psig.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(false)
        );
        let sig = assert_vm_vs_ref(
            &format!("ad_adapt_{i}"),
            "AdaptorSig.adapt",
            &[psig.clone(), st[0].clone()],
            1,
        )
        .unwrap();
        assert_eq!(
            assert_vm_vs_ref(
                &format!("ad_ver_{i}"),
                "AdaptorSig.verify",
                &[kp[1].clone(), msg, sig.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        let ext = assert_vm_vs_ref(
            &format!("ad_ext_{i}"),
            "AdaptorSig.extract",
            &[psig, sig],
            1,
        )
        .unwrap();
        assert!(values_equal(&ext, &st[0]));
        c_adaptor += 8;
    }
    total_checks += c_adaptor;

    // 16) BroadcastEnc — 320+ checks across varied recipient subsets
    let mut c_bc = 0usize;
    let Value::Tuple(bc_kp) =
        assert_vm_vs_ref("bc_setup", "BroadcastEnc.setup", &[Value::Int(8)], 100_000).unwrap()
    else {
        unreachable!()
    };
    c_bc += 1;
    let mut bc_sks = Vec::with_capacity(8);
    for u in 1..=8i128 {
        bc_sks.push(
            assert_vm_vs_ref(
                &format!("bc_kg_{u}"),
                "BroadcastEnc.keygen",
                &[bc_kp[1].clone(), Value::Int(u)],
                1,
            )
            .unwrap(),
        );
        c_bc += 1;
    }
    for i in 0..35 {
        let mask = (rng.next_u64() as u8).max(if i == 0 { 0 } else { 1 });
        let sub: Vec<i128> = (1..=8i128).filter(|u| ((mask >> (u - 1)) & 1) == 1).collect();
        let rset = Value::List(sub.iter().map(|&u| Value::Int(u)).collect());
        let msg = Value::Str(format!("broadcast-msg-{i}"));
        let ct = assert_vm_vs_ref(
            &format!("bc_enc_{i}"),
            "BroadcastEnc.encrypt",
            &[bc_kp[0].clone(), rset.clone(), msg.clone()],
            101_000 + i as u64,
        )
        .unwrap();
        c_bc += 1;
        for u in 1..=8usize {
            let dec = assert_vm_vs_ref(
                &format!("bc_dec_{i}_u{u}"),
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
            c_bc += 1;
        }
    }
    total_checks += c_bc;

    // 17) TraitorTracing — 320+ checks across all cutoffs + coalition tracing
    let mut c_tt = 0usize;
    let Value::Tuple(tt_kp) =
        assert_vm_vs_ref("tt_setup", "TraitorTracing.setup", &[Value::Int(6)], 110_000).unwrap()
    else {
        unreachable!()
    };
    c_tt += 1;
    let mut tt_sks = Vec::with_capacity(6);
    for u in 1..=6i128 {
        tt_sks.push(
            assert_vm_vs_ref(
                &format!("tt_kg_{u}"),
                "TraitorTracing.keygen",
                &[tt_kp[1].clone(), Value::Int(u)],
                1,
            )
            .unwrap(),
        );
        c_tt += 1;
    }
    for i in 0..42 {
        let cutoff = ((i % 7) + 1) as i128;
        let msg = Value::Str(format!("tt-msg-{i}"));
        let ct = assert_vm_vs_ref(
            &format!("tt_enc_{i}"),
            "TraitorTracing.encrypt_index",
            &[tt_kp[0].clone(), msg.clone(), Value::Int(cutoff)],
            111_000 + i as u64,
        )
        .unwrap();
        c_tt += 1;
        for u in 1..=6usize {
            let dec = assert_vm_vs_ref(
                &format!("tt_dec_{i}_u{u}"),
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
            c_tt += 1;
        }
    }
    for i in 0..20 {
        let idx_a = i % 6;
        let idx_b = (i * 3 + 1) % 6;
        let coal = Value::List(vec![tt_sks[idx_a].clone(), tt_sks[idx_b].clone()]);
        let traced = assert_vm_vs_ref(
            &format!("tt_trace_{i}"),
            "TraitorTracing.trace_keys",
            &[tt_kp[0].clone(), tt_kp[1].clone(), coal],
            112_000 + i as u64,
        )
        .unwrap();
        let expected_max = (idx_a.max(idx_b) + 1) as i128;
        assert_eq!(traced, Value::Int(expected_max));
        c_tt += 1;
    }
    total_checks += c_tt;

    let elapsed_s = t0.elapsed().as_secs_f64();
    println!(
        "\n=== Phase 8 Mega-Sanity 10,000+ Randomized Differential Parity ===\n\
         Total Differential Checks : {total_checks} (target >= 10,000)\n\
         HMAC={c_hmac}, CTR={c_ctr}, OFB={c_ofb}, CFB={c_cfb}, CMAC={c_cmac}, Shamir={c_shamir}\n\
         ElGamal={c_elgamal}, Rabin={c_rabin}, GM={c_gm}, Paillier={c_paillier}\n\
         RSA_OAEP={c_oaep}, RSA_PSS={c_pss}, VDF={c_vdf}, TLP={c_tlp}\n\
         AdaptorSig={c_adaptor}, BroadcastEnc={c_bc}, TraitorTracing={c_tt}\n\
         Divergences               : 0\n\
         Elapsed                   : {elapsed_s:.2} s\n"
    );
    assert!(
        total_checks >= 10_000,
        "expected >= 10,000 differential parity checks, ran {total_checks}"
    );
}

// ===========================================================================
// 2. 8-Thread Concurrency & Cross-Thread Determinism Stress Test
// ===========================================================================

/// Execute a deterministic workload touching ALL 8 self-hosted `.oven` stdlib modules
/// (`hmac_sha256`, `aes_modes`, `shamir`, `elgamal`, `rabin_gm_paillier`, `rsa_padding`,
/// `frontier_modes`, `protocols`) under a given seed and return all output values.
fn run_all_8_modules_workload(seed: u64, rsa_pk: &Value, rsa_sk: &Value) -> Vec<Value> {
    let mut rng = Rng64::new(seed);
    let mut outputs = Vec::with_capacity(24);

    // Module 1: hmac_sha256.oven
    let h_key = rng.bytes(32);
    let h_msg = rng.bytes(77);
    outputs.push(
        assert_vm_vs_ref(
            "mt_hmac",
            "HMAC_SHA256",
            &[Value::Bytes(h_key), Value::Bytes(h_msg)],
            seed,
        )
        .unwrap(),
    );

    // Module 2: aes_modes.oven (CTR, OFB, CFB, CMAC)
    let k16 = rng.bytes(16);
    let iv16 = rng.bytes(16);
    let pt = rng.bytes(53);
    for op in ["AES_CTR.encrypt", "AES_OFB.encrypt", "AES_CFB.encrypt"] {
        outputs.push(
            assert_vm_vs_ref(
                op,
                op,
                &[
                    Value::Bytes(pt.clone()),
                    Value::Bytes(k16.clone()),
                    Value::Bytes(iv16.clone()),
                ],
                seed,
            )
            .unwrap(),
        );
    }
    outputs.push(
        assert_vm_vs_ref(
            "mt_cmac",
            "AES_CMAC.mac",
            &[Value::Bytes(k16), Value::Bytes(pt)],
            seed,
        )
        .unwrap(),
    );

    // Module 3: shamir.oven
    let secret = (rng.next_u64() % 1_000_000) as i128;
    let shares = assert_vm_vs_ref(
        "mt_shamir_split",
        "Shamir.split",
        &[Value::Int(secret), Value::Int(3), Value::Int(5)],
        seed.wrapping_add(11),
    )
    .unwrap();
    let Value::List(ref sh_list) = shares else {
        unreachable!()
    };
    let rec = assert_vm_vs_ref(
        "mt_shamir_rec",
        "Shamir.reconstruct",
        &[Value::List(sh_list[..3].to_vec())],
        seed,
    )
    .unwrap();
    assert_eq!(rec, Value::Int(secret));
    outputs.push(shares);
    outputs.push(rec);

    // Module 4: elgamal.oven
    let eg_kp = assert_vm_vs_ref("mt_eg_kg", "ElGamal.keygen", &[], seed.wrapping_add(22)).unwrap();
    let Value::Tuple(ref eg_pair) = eg_kp else {
        unreachable!()
    };
    let eg_ct = assert_vm_vs_ref(
        "mt_eg_enc",
        "ElGamal.encrypt",
        &[eg_pair[0].clone(), Value::Int((seed % 200) as i128)],
        seed.wrapping_add(23),
    )
    .unwrap();
    let eg_dec = assert_vm_vs_ref(
        "mt_eg_dec",
        "ElGamal.decrypt",
        &[eg_pair[1].clone(), eg_ct.clone()],
        seed,
    )
    .unwrap();
    assert_eq!(eg_dec, Value::Int((seed % 200) as i128));
    outputs.push(eg_ct);

    // Module 5: rabin_gm_paillier.oven
    let rab_kp = assert_vm_vs_ref(
        "mt_rabin_kg",
        "Rabin.keygen",
        &[Value::Int(48)],
        seed.wrapping_add(31),
    )
    .unwrap();
    let gm_kp = assert_vm_vs_ref(
        "mt_gm_kg",
        "GoldwasserMicali.keygen",
        &[Value::Int(48)],
        seed.wrapping_add(32),
    )
    .unwrap();
    let Value::Tuple(ref gm_pair) = gm_kp else {
        unreachable!()
    };
    let gm_ct = assert_vm_vs_ref(
        "mt_gm_enc",
        "GoldwasserMicali.encrypt",
        &[gm_pair[0].clone(), Value::Int((seed % 2) as i128)],
        seed.wrapping_add(33),
    )
    .unwrap();
    let pail_kp = assert_vm_vs_ref(
        "mt_pail_kg",
        "Paillier.keygen",
        &[Value::Int(48)],
        seed.wrapping_add(34),
    )
    .unwrap();
    outputs.push(rab_kp);
    outputs.push(gm_ct);
    outputs.push(pail_kp);

    // Module 6: rsa_padding.oven (RSA-OAEP + RSA-PSS)
    let rsa_msg = rng.bytes(20);
    let oaep_ct = assert_vm_vs_ref(
        "mt_oaep_enc",
        "RSA_OAEP.encrypt",
        &[rsa_pk.clone(), Value::Bytes(rsa_msg.clone())],
        seed.wrapping_add(41),
    )
    .unwrap();
    let oaep_dec = assert_vm_vs_ref(
        "mt_oaep_dec",
        "RSA_OAEP.decrypt",
        &[rsa_sk.clone(), oaep_ct.clone()],
        seed,
    )
    .unwrap();
    assert_eq!(oaep_dec.as_bytes().unwrap(), rsa_msg);
    let pss_sig = assert_vm_vs_ref(
        "mt_pss_sign",
        "RSA_PSS.sign",
        &[rsa_sk.clone(), Value::Bytes(rsa_msg.clone()), Value::Int(16)],
        seed.wrapping_add(42),
    )
    .unwrap();
    let pss_ok = assert_vm_vs_ref(
        "mt_pss_ver",
        "RSA_PSS.verify",
        &[rsa_pk.clone(), Value::Bytes(rsa_msg), pss_sig.clone(), Value::Int(16)],
        seed,
    )
    .unwrap();
    assert_eq!(pss_ok, Value::Bool(true));
    outputs.push(oaep_ct);
    outputs.push(pss_sig);

    // Module 7: frontier_modes.oven (VDF, TLP, AdaptorSig, BroadcastEnc, TraitorTracing)
    let n_mod = Value::Int(10_000_000_000_000_000_051i128 * 10_000_000_000_000_000_099i128);
    let vdf_out = assert_vm_vs_ref(
        "mt_vdf",
        "VDF.eval",
        &[Value::Int(7 + (seed % 100) as i128), Value::Int(12), n_mod.clone()],
        seed,
    )
    .unwrap();
    let tlp_out = assert_vm_vs_ref(
        "mt_tlp",
        "TLP.lock",
        &[Value::Str(format!("mt-{seed}")), Value::Int(10), n_mod],
        seed.wrapping_add(51),
    )
    .unwrap();
    let ad_kp = assert_vm_vs_ref(
        "mt_ad_kg",
        "AdaptorSig.keygen",
        &[],
        seed.wrapping_add(52),
    )
    .unwrap();
    let bc_kp = assert_vm_vs_ref(
        "mt_bc_setup",
        "BroadcastEnc.setup",
        &[Value::Int(4)],
        seed.wrapping_add(53),
    )
    .unwrap();
    let tt_kp = assert_vm_vs_ref(
        "mt_tt_setup",
        "TraitorTracing.setup",
        &[Value::Int(4)],
        seed.wrapping_add(54),
    )
    .unwrap();
    outputs.push(vdf_out);
    outputs.push(tlp_out);
    outputs.push(ad_kp);
    outputs.push(bc_kp);
    outputs.push(tt_kp);

    // Module 8: protocols.oven (`std.proto.*` namespace)
    let proto_ast = parse(
        r#"
(std.proto.PSI.name, std.proto.PSI_CA.name, std.proto.OT.name, std.proto.NSL.name, std.proto.TLS13.theorem)
"#,
    )
    .unwrap();
    let proto_val = with_mode(SelfHostedMode::SelfHosted, || {
        roast_file(
            &proto_ast,
            EvalOptions {
                seed,
                ..Default::default()
            },
        )
        .unwrap()
        .last_value
    });
    outputs.push(proto_val);

    outputs
}

#[test]
fn mega_sanity_8_threads_concurrent_stdlib_and_determinism_stress() {
    assert_eq!(list_self_hosted_modules().len(), 13);
    let t0 = Instant::now();

    let mut prep = EvalSession::new(EvalOptions {
        seed: 0x7777,
        ..Default::default()
    });
    // STD-13: explicit allow_insecure_bits=true opt-in for fast 768-bit stress test key
    let allow_toy = [("allow_insecure_bits".to_string(), Value::Bool(true))];
    let Value::Tuple(rsa_kp) =
        call_builtin("RSA_OAEP.keygen", &[Value::Int(768)], &allow_toy, &mut prep).unwrap()
    else {
        unreachable!()
    };
    let (rsa_pk, rsa_sk) = (rsa_kp[0].clone(), rsa_kp[1].clone());

    // Part A: 8 OS threads concurrently running 5 rounds each with DISTINCT deterministic seeds
    const THREADS: usize = 8;
    const ROUNDS: usize = 5;

    let distinct_results: Vec<Vec<Vec<Value>>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(THREADS);
        for tid in 0..THREADS {
            let pk = rsa_pk.clone();
            let sk = rsa_sk.clone();
            handles.push(scope.spawn(move || {
                let mut per_round = Vec::with_capacity(ROUNDS);
                for round in 0..ROUNDS {
                    let seed = 0xA000_0000u64 + (tid as u64) * 1000 + (round as u64);
                    per_round.push(run_all_8_modules_workload(seed, &pk, &sk));
                }
                per_round
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("worker thread panicked during distinct-seed stress"))
            .collect()
    });

    // Cross-check every thread's round-0 output against a fresh sequential main-thread execution
    // to prove zero thread-local state leakage or RNG cross-contamination!
    for (tid, rounds) in distinct_results.iter().enumerate() {
        let seed0 = 0xA000_0000u64 + (tid as u64) * 1000;
        let expected = run_all_8_modules_workload(seed0, &rsa_pk, &rsa_sk);
        assert_eq!(rounds[0].len(), expected.len());
        for (i, (got, exp)) in rounds[0].iter().zip(expected.iter()).enumerate() {
            assert!(
                values_equal(got, exp),
                "thread {tid} output[{i}] diverged from sequential golden run (state/RNG leakage!)"
            );
        }
    }

    // Part B: 8 OS threads concurrently running the EXACT SAME seed across 4 rounds each —
    // assert bit-exact cross-thread deterministic reproducibility!
    let shared_seed = 0xDEAD_BEEF_CAFE_0008u64;
    let identical_results: Vec<Vec<Vec<Value>>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(THREADS);
        for _ in 0..THREADS {
            let pk = rsa_pk.clone();
            let sk = rsa_sk.clone();
            handles.push(scope.spawn(move || {
                let mut per_round = Vec::with_capacity(4);
                for round in 0..4u64 {
                    per_round.push(run_all_8_modules_workload(
                        shared_seed.wrapping_add(round),
                        &pk,
                        &sk,
                    ));
                }
                per_round
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("worker thread panicked during identical-seed stress"))
            .collect()
    });

    let baseline = &identical_results[0];
    for (tid, rounds) in identical_results.iter().enumerate().skip(1) {
        assert_eq!(rounds.len(), baseline.len());
        for (r, (got_vec, base_vec)) in rounds.iter().zip(baseline.iter()).enumerate() {
            assert_eq!(got_vec.len(), base_vec.len());
            for (k, (got, base)) in got_vec.iter().zip(base_vec.iter()).enumerate() {
                assert!(
                    values_equal(got, base),
                    "cross-thread determinism violation: thread {tid} round {r} item {k} != thread 0"
                );
            }
        }
    }

    let elapsed_s = t0.elapsed().as_secs_f64();
    println!(
        "\n=== Phase 8 8-Thread Concurrency & Determinism Stress ===\n\
         OS Threads                : {THREADS}\n\
         Modules Per Thread        : 8 / 8 embedded `.oven` stdlib modules\n\
         Distinct-Seed Workloads   : {} ({THREADS} threads x {ROUNDS} rounds)\n\
         Identical-Seed Workloads  : {} ({THREADS} threads x 4 rounds, bit-exact match)\n\
         Panics / Races / Leaks    : 0\n\
         Elapsed                   : {elapsed_s:.2} s\n",
        THREADS * ROUNDS,
        THREADS * 4
    );
}

// ===========================================================================
// 3. 500+ Error-Semantics Parity Stress (Self-Hosted VM vs. Rust Reference)
// ===========================================================================

#[test]
fn mega_sanity_500_plus_error_semantics_parity_stress() {
    let t0 = Instant::now();
    let mut rng = Rng64::new(0xBAD0_C0DE_0500);
    let mut rejected_checks = 0usize;

    let valid_key16 = vec![0x2bu8; 16];
    let valid_iv16 = vec![0x11u8; 16];

    // 1) Bad key lengths across AES_CTR, AES_OFB, AES_CFB, AES_CMAC (120 calls)
    let bad_key_lens = [0usize, 1, 4, 8, 12, 15, 17, 20, 24, 31, 32, 33, 48, 64, 100];
    for (idx, &klen) in bad_key_lens.iter().enumerate() {
        let bad_key = rng.bytes(klen);
        let msg = rng.bytes(32);
        for op in [
            "AES_CTR.encrypt",
            "AES_CTR.decrypt",
            "AES_OFB.encrypt",
            "AES_OFB.decrypt",
            "AES_CFB.encrypt",
            "AES_CFB.decrypt",
        ] {
            assert_both_reject(
                &format!("bad_key_{op}_{klen}"),
                op,
                &[
                    Value::Bytes(msg.clone()),
                    Value::Bytes(bad_key.clone()),
                    Value::Bytes(valid_iv16.clone()),
                ],
                idx as u64,
            );
            rejected_checks += 1;
        }
        assert_both_reject(
            &format!("bad_key_cmac_mac_{klen}"),
            "AES_CMAC.mac",
            &[Value::Bytes(bad_key.clone()), Value::Bytes(msg.clone())],
            idx as u64,
        );
        assert_both_reject(
            &format!("bad_key_cmac_ver_{klen}"),
            "AES_CMAC.verify",
            &[
                Value::Bytes(bad_key),
                Value::Bytes(msg),
                Value::Bytes(vec![0u8; 16]),
            ],
            idx as u64,
        );
        rejected_checks += 2;
    }

    // 2) Bad IV lengths across AES_CTR, AES_OFB, AES_CFB (90 calls)
    let bad_iv_lens = [0usize, 1, 4, 8, 11, 12, 14, 15, 17, 18, 24, 31, 32, 48, 64];
    for (idx, &ivlen) in bad_iv_lens.iter().enumerate() {
        let bad_iv = rng.bytes(ivlen);
        let msg = rng.bytes(24);
        for op in [
            "AES_CTR.encrypt",
            "AES_CTR.decrypt",
            "AES_OFB.encrypt",
            "AES_OFB.decrypt",
            "AES_CFB.encrypt",
            "AES_CFB.decrypt",
        ] {
            assert_both_reject(
                &format!("bad_iv_{op}_{ivlen}"),
                op,
                &[
                    Value::Bytes(msg.clone()),
                    Value::Bytes(valid_key16.clone()),
                    Value::Bytes(bad_iv.clone()),
                ],
                idx as u64,
            );
            rejected_checks += 1;
        }
    }

    // 3) Tampered, truncated, and oversized CMAC tags (60 calls)
    let mut prep = EvalSession::new(EvalOptions {
        seed: 500,
        ..Default::default()
    });
    for i in 0..30 {
        let mlen = rng.range(0, 80);
        let msg = rng.bytes(mlen);
        let tag = call_builtin_legacy(
            "AES_CMAC.mac",
            &[Value::Bytes(valid_key16.clone()), Value::Bytes(msg.clone())],
            &mut prep,
        )
        .unwrap()
        .as_bytes()
        .unwrap();
        let mut flipped = tag.clone();
        flipped[i % 16] ^= 0xFF;
        assert_both_reject(
            &format!("cmac_flipped_{i}"),
            "AES_CMAC.verify",
            &[
                Value::Bytes(valid_key16.clone()),
                Value::Bytes(msg.clone()),
                Value::Bytes(flipped),
            ],
            1,
        );
        let wrong_len = if i % 2 == 0 {
            tag[..(i % 15)].to_vec()
        } else {
            let mut ext = tag;
            ext.push(0x00);
            ext
        };
        assert_both_reject(
            &format!("cmac_badlen_{i}"),
            "AES_CMAC.verify",
            &[
                Value::Bytes(valid_key16.clone()),
                Value::Bytes(msg),
                Value::Bytes(wrong_len),
            ],
            1,
        );
        rejected_checks += 2;
    }

    // 4) Invalid Shamir share counts, negative thresholds, t > n, duplicate x-coords, empty list (60 calls)
    for i in 0..15i128 {
        assert_both_reject(
            &format!("shamir_t0_{i}"),
            "Shamir.split",
            &[Value::Int(i), Value::Int(0), Value::Int(3 + i)],
            1,
        );
        assert_both_reject(
            &format!("shamir_neg_t_{i}"),
            "Shamir.split",
            &[Value::Int(i), Value::Int(-1 - i), Value::Int(5)],
            1,
        );
        assert_both_reject(
            &format!("shamir_t_gt_n_{i}"),
            "Shamir.split",
            &[Value::Int(i), Value::Int(5 + i), Value::Int(4 + i)],
            1,
        );
        let dup = Value::List(vec![
            Value::Tuple(vec![Value::Int(1 + i), Value::Int(10)]),
            Value::Tuple(vec![Value::Int(1 + i), Value::Int(20)]),
        ]);
        assert_both_reject(&format!("shamir_dup_{i}"), "Shamir.reconstruct", &[dup], 1);
        rejected_checks += 4;
    }

    // 5) ElGamal / Rabin / GoldwasserMicali / Paillier malformed calls (60 calls)
    let Value::Tuple(eg_kp) = call_builtin("ElGamal.keygen", &[], &[], &mut prep).unwrap() else {
        unreachable!()
    };
    let Value::Tuple(gm_kp) =
        call_builtin("GoldwasserMicali.keygen", &[Value::Int(32)], &[], &mut prep).unwrap()
    else {
        unreachable!()
    };
    for i in 0..15i128 {
        // ElGamal out-of-range plaintext (> 256) cannot be decrypted
        let ct_oob = call_builtin(
            "ElGamal.encrypt",
            &[eg_kp[0].clone(), Value::Int(257 + i * 17)],
            &[],
            &mut prep,
        )
        .unwrap();
        assert_both_reject(
            &format!("eg_oob_{i}"),
            "ElGamal.decrypt",
            &[eg_kp[1].clone(), ct_oob],
            1,
        );
        // Rabin non-Blum prime (p = 5 + 4*i is 1 mod 4)
        assert_both_reject(
            &format!("rabin_nonblum_{i}"),
            "Rabin.invert",
            &[Value::Int(5 + 4 * i), Value::Int(7), Value::Int(4)],
            1,
        );
        // Rabin invalid bit-size
        assert_both_reject(
            &format!("rabin_badbits_{i}"),
            "Rabin.keygen",
            &[Value::Int(i)],
            1,
        );
        // GM invalid bit value (2 + i)
        assert_both_reject(
            &format!("gm_badbit_{i}"),
            "GoldwasserMicali.encrypt",
            &[gm_kp[0].clone(), Value::Int(2 + i)],
            1,
        );
        rejected_checks += 4;
    }

    // 6) RSA-OAEP & RSA-PSS malformed padding, truncated/oversized ciphertexts, bad salt len (100 calls)
    // STD-13: explicit allow_insecure_bits=true opt-in for fast 768-bit stress test key
    let allow_toy = [("allow_insecure_bits".to_string(), Value::Bool(true))];
    let Value::Tuple(rsa_kp) =
        call_builtin("RSA_OAEP.keygen", &[Value::Int(768)], &allow_toy, &mut prep).unwrap()
    else {
        unreachable!()
    };
    let (rsa_pk, rsa_sk) = (rsa_kp[0].clone(), rsa_kp[1].clone());
    let valid_oaep_ct = call_builtin(
        "RSA_OAEP.encrypt",
        &[rsa_pk.clone(), Value::Bytes(b"hello-oaep".to_vec())],
        &[],
        &mut prep,
    )
    .unwrap()
    .as_bytes()
    .unwrap();
    let valid_pss_sig = call_builtin(
        "RSA_PSS.sign",
        &[rsa_sk.clone(), Value::Bytes(b"hello-pss".to_vec()), Value::Int(20)],
        &[],
        &mut prep,
    )
    .unwrap()
    .as_bytes()
    .unwrap();

    for i in 0..25 {
        // Oversized OAEP plaintext (> 30 bytes for 768-bit RSA)
        assert_both_reject(
            &format!("oaep_oversize_{i}"),
            "RSA_OAEP.encrypt",
            &[rsa_pk.clone(), Value::Bytes(rng.bytes(31 + i))],
            1,
        );
        // Truncated or bit-flipped OAEP ciphertext (bad OAEP padding)
        let bad_ct = if i % 2 == 0 {
            valid_oaep_ct[..(i * 3).min(valid_oaep_ct.len() - 1)].to_vec()
        } else {
            let mut c = valid_oaep_ct.clone();
            let cidx = i % c.len();
            c[cidx] ^= 0x55;
            c
        };
        assert_both_reject(
            &format!("oaep_badpad_{i}"),
            "RSA_OAEP.decrypt",
            &[rsa_sk.clone(), Value::Bytes(bad_ct)],
            1,
        );
        // Truncated or bit-flipped PSS signature (bad PSS padding)
        let bad_sig = if i % 2 == 0 {
            valid_pss_sig[..(i * 3).min(valid_pss_sig.len() - 1)].to_vec()
        } else {
            let mut s = valid_pss_sig.clone();
            let sidx = i % s.len();
            s[sidx] ^= 0xAA;
            s
        };
        assert_both_reject(
            &format!("pss_badpad_{i}"),
            "RSA_PSS.verify",
            &[
                rsa_pk.clone(),
                Value::Bytes(b"hello-pss".to_vec()),
                Value::Bytes(bad_sig),
                Value::Int(20),
            ],
            1,
        );
        // Invalid PSS salt length (negative or too large for 768-bit modulus)
        let bad_salt = if i % 2 == 0 { -(1 + i as i128) } else { 80 + i as i128 };
        assert_both_reject(
            &format!("pss_badsalt_{i}"),
            "RSA_PSS.sign",
            &[rsa_sk.clone(), Value::Bytes(b"msg".to_vec()), Value::Int(bad_salt)],
            1,
        );
        rejected_checks += 4;
    }

    // 7) Frontier modes & HMAC arity / malformed calls (60 calls)
    let n_mod = Value::Int(10_000_000_000_000_000_051i128 * 10_000_000_000_000_000_099i128);
    let Value::Tuple(bc_kp) =
        call_builtin("BroadcastEnc.setup", &[Value::Int(4)], &[], &mut prep).unwrap()
    else {
        unreachable!()
    };
    let Value::Tuple(tt_kp) =
        call_builtin("TraitorTracing.setup", &[Value::Int(4)], &[], &mut prep).unwrap()
    else {
        unreachable!()
    };
    for i in 0..15 {
        // VDF invalid modulus (n <= 2) or negative T
        assert_both_reject(
            &format!("vdf_badmod_{i}"),
            "VDF.eval",
            &[Value::Int(2), Value::Int(5), Value::Int((i % 3) as i128)],
            1,
        );
        // TLP wrong-T unlock
        let Value::Tuple(ac) = call_builtin(
            "TLP.lock",
            &[Value::Str("secret".into()), Value::Int(15), n_mod.clone()],
            &[],
            &mut prep,
        )
        .unwrap()
        else {
            unreachable!()
        };
        assert_both_reject(
            &format!("tlp_wrong_t_{i}"),
            "TLP.unlock",
            &[ac[0].clone(), ac[1].clone(), Value::Int((i % 14) as i128), n_mod.clone()],
            1,
        );
        // BroadcastEnc invalid user ID (0 or > N)
        let bad_uid = if i % 2 == 0 { 0 } else { 5 + i as i128 };
        assert_both_reject(
            &format!("bc_baduid_{i}"),
            "BroadcastEnc.keygen",
            &[bc_kp[1].clone(), Value::Int(bad_uid)],
            1,
        );
        // TraitorTracing invalid user ID (0 or > N)
        assert_both_reject(
            &format!("tt_baduid_{i}"),
            "TraitorTracing.keygen",
            &[tt_kp[1].clone(), Value::Int(bad_uid)],
            1,
        );
        // HMAC wrong arity
        assert_both_reject(
            &format!("hmac_arity_{i}"),
            "HMAC_SHA256",
            &[Value::Bytes(rng.bytes(16))],
            1,
        );
        rejected_checks += 5;
    }

    let elapsed_s = t0.elapsed().as_secs_f64();
    println!(
        "\n=== Phase 8 Error-Semantics Parity Stress ===\n\
         Malformed Calls Rejected Identically : {rejected_checks} / {rejected_checks} (target >= 500)\n\
         Divergences                          : 0\n\
         Elapsed                              : {elapsed_s:.2} s\n"
    );
    assert!(
        rejected_checks >= 500,
        "expected >= 500 malformed rejection parity checks, ran {rejected_checks}"
    );
}

//! Spec 17 Batch 5B (`B5B-A2`) regression suite covering:
//! - `FAM-31` (`targeted.rs`):
//!   - `Opus:RT-4-4` / `Opus:RT-4-6` / `Kimi:RT-4-7`: skipped checks fold verdict to `Underbaked`
//!     (never `Baked` / `NoAttackFound`); ECDSA exact nonce reuse runs even with >64 samples.
//!   - `DS:EXT-GW5-113`: algebraic RSA `dp`/`dq` validation (`e * dp % (p - 1) == 1`).
//!   - `DS:EXT-GW5-125`: duplicate identical RSA moduli emit warning, not `BRK-RSA-GCD` KeyRecovery.
//!   - `DS:EXT-GW5-158`: unknown-curve ECDSA nonce reuse without `public_key` refuses fabricated KeyRecovery.
//!   - `DS:EXT-GW5-201`: underdetermined HNP without `public_key` skips instead of fabricated KeyRecovery.
//!   - `DS:EXT-GW5-43` / `Kimi:RT-4-7` / `DS:EXT-GW5-63`: composite DLP `p` and composite ECDSA `curve_order_q` rejected.
//!   - `DS:EXT-GW5-94`: vacuous `small_lwe` (`2 * error_bound + 1 >= q`) rejected instead of fabricated `s=0` KeyRecovery.
//!   - `Kimi:RT-1-14`: perfect-power RSA modulus (`n = p^3`) rejected in audit and `select_key`.
//! - `FAM-32` (`proto_falsify.rs`):
//!   - `DS:EXT-GW5-163`: `u128` modulus `2^64` never panics in nonce-algebra elimination.
//!   - `Opus:RT-4-5`: active game probes detect `C03` fixed signing nonce, `C06` cross-call CTR reuse,
//!     `G20` `pk == sk` KEM, and `C09`/`H01` AEAD ignoring `aad` (with healthy controls).
//!   - `DS:EXT-GW5-228`: unrelated `assert(true)` does not suppress Weak Fiat-Shamir (`PROTO-FROZEN-HEART`).
//!   - `DS:EXT-GW5-77`: per-party nonce scoping avoids false positive when distinct parties sample `r`.
//!   - `Q3.8:EXT-GW5-15`: nonce-first `encrypt(nonce, key, msg)` still flags hoisted nonce reuse.
//! - `FAM-34` (`reduction_falsify.rs`):
//!   - `DS:EXT-GW5-114`: injective canonical keys distinguish `("a", "b")` from `("a\", \"b",)`.
//!   - `DS:EXT-GW5-123`: `IfExpr` evaluates `if false then 1 else 0` to `0`.
//!   - `DS:EXT-GW5-39`: `my_negl_budget = 1/2` is not treated as `negl` (`0`).
//!   - `DS:EXT-GW5-71`: lexical module scope resolves `M.G` / `M.H` before globals.
//!   - `DS:EXT-GW5-72` & `Kimi:RT-3-5`: `const` substitution, `0^sym` fail-closed, `q^(a+b) - q^a*q^b == 0`.
//!   - `DS:EXT-GW5-90`: `Set` literal deduplication (`{0, 0, 1}` == `{0, 1}`).
//!   - `Kimi:RT-3-13`: `Z(5)` modular ring arithmetic keeps bijections (`x+1`, `-x`, `x-1`, `2*x`) at TVD 0.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::One;
use proofoven_cryptanalysis::targeted::{
    audit_targets, parse_bigint, select_key, AttackBudget, AuditPolicy, CheckStatus,
    ConcreteTarget, DiscreteLogTarget, EcdsaHnpTarget, EcdsaPublicKey, EcdsaSample, KeyCandidate,
    RsaKeyTarget, RsaModuliTarget, SelectionPolicy, SmallLweTarget,
};
use proofoven_cryptanalysis::{run_l1_falsifier_with_options, AnalysisReport, AttackOptions};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_syntax::parse;

fn bi(s: &str) -> BigInt {
    parse_bigint(s).expect("valid bigint")
}

fn mod_norm(a: &BigInt, m: &BigInt) -> BigInt {
    let r = a % m;
    if r < BigInt::from(0) { r + m } else { r }
}

fn mod_inv(a: &BigInt, m: &BigInt) -> Option<BigInt> {
    let eg = mod_norm(a, m).extended_gcd(m);
    if eg.gcd.is_one() {
        Some(mod_norm(&eg.x, m))
    } else {
        None
    }
}

fn run_l1(src: &str) -> AnalysisReport {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
    let compiled = lower_and_check(ast);
    run_l1_falsifier_with_options(&compiled.ir, AttackOptions::with_seed(0xB5B0_2027))
}

fn p256_order() -> BigInt {
    proofoven_eval::stdlib::crypto::ec_order_for_curve("P256")
}

fn p256_mul_g(k: &BigInt) -> (BigInt, BigInt) {
    use proofoven_eval::stdlib::crypto::{curve_generator, ec_scalar_mul};
    use proofoven_eval::Value;
    let g = curve_generator("P256");
    match ec_scalar_mul(&g, k).expect("ec_scalar_mul") {
        Value::Map(m) => {
            let x = match m.get("x").expect("x") {
                Value::BigInt(v) => v.clone(),
                other => panic!("unexpected x: {other:?}"),
            };
            let y = match m.get("y").expect("y") {
                Value::BigInt(v) => v.clone(),
                other => panic!("unexpected y: {other:?}"),
            };
            (x, y)
        }
        other => panic!("unexpected point: {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// FAM-31 (`targeted.rs`)
// ---------------------------------------------------------------------------

#[test]
fn fam31_skipped_checks_fold_verdict_to_underbaked_and_reuse_runs_past_64() {
    // Opus:RT-4-4 / Opus:RT-4-6: >256-bit RSA exceeds factoring cap and must NOT be Baked.
    let p2 = (BigInt::one() << 130usize) + BigInt::from(169u32);
    let q2 = (BigInt::one() << 131usize) + BigInt::from(39u32);
    let n = &p2 * &q2;
    let policy = AuditPolicy {
        min_rsa_bits: 128,
        ..AuditPolicy::default()
    };
    let mut budget = AttackBudget::default();
    let rep_rsa = audit_targets(
        &[ConcreteTarget::RsaKey(RsaKeyTarget::public(n, BigInt::from(65537u32)))],
        &policy,
        &mut budget,
    );
    assert_eq!(rep_rsa.verdict, OvenVerdict::Underbaked);
    assert_eq!(rep_rsa.targets[0].verdict(), OvenVerdict::Underbaked);
    assert!(rep_rsa.targets[0]
        .checks
        .iter()
        .any(|c| matches!(c.status, CheckStatus::Skipped { .. })));

    // Opus:RT-4-6: >64 ECDSA signatures with an exact nonce reuse MUST still recover sk.
    let ord = p256_order();
    let d_true = bi("0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
    let k_reused = bi("0x0fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321");
    let (rx, _) = p256_mul_g(&k_reused);
    let r = mod_norm(&rx, &ord);
    let (px, py) = p256_mul_g(&d_true);
    let z1 = bi("0x1111");
    let z2 = bi("0x2222");
    let k_inv = mod_inv(&k_reused, &ord).unwrap();
    let s1 = mod_norm(&(&k_inv * (&z1 + &r * &d_true)), &ord);
    let s2 = mod_norm(&(&k_inv * (&z2 + &r * &d_true)), &ord);
    let mut samples = vec![
        EcdsaSample { r: r.clone(), s: s1, z: z1, leaked_value: None },
        EcdsaSample { r, s: s2, z: z2, leaked_value: None },
    ];
    for i in 3..=65u64 {
        samples.push(EcdsaSample {
            r: BigInt::from(1000 + i),
            s: BigInt::from(2000 + i),
            z: BigInt::from(3000 + i),
            leaked_value: None,
        });
    }
    let mut budget = AttackBudget::default();
    let rep_reuse = audit_targets(
        &[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
            label: Some("reuse_65".to_string()),
            curve_order_q: ord.clone(),
            samples,
            leaked_msb_bits: None,
            leaked_lsb_bits: None,
            public_key: Some(EcdsaPublicKey {
                curve: "P256".to_string(),
                x: Some(px),
                y: Some(py),
                exp: None,
                inf: false,
            }),
            bkz_block_size: None,
        })],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert_eq!(rep_reuse.verdict, OvenVerdict::Burnt);
    assert!(rep_reuse.witnesses.iter().any(|w| w.attack_id == "BRK-ECDSA-HNP"));
}

#[test]
fn fam31_invalid_rsa_dp_rejected_algebraically() {
    // DS:EXT-GW5-113: choose prime p where e*dp ≡ 1 mod (p-1)/2 but NOT mod (p-1).
    let p = bi("23"); // p - 1 = 22, (p - 1)/2 = 11
    let q = bi("29"); // q - 1 = 28
    let n = &p * &q;
    let e = BigInt::from(3u32);
    // For p=23, e=3: true dp = 3^-1 mod 22 = 15. Wrong dp = 4 satisfies 3*4=12 ≡ 1 mod 11, NOT mod 22!
    let dp_wrong = BigInt::from(4u32);
    let dq_good = mod_inv(&e, &(&q - BigInt::one())).unwrap();
    let mut key = RsaKeyTarget::public(n, e);
    key.p = Some(p);
    key.q = Some(q);
    key.dp = Some(dp_wrong);
    key.dq = Some(dq_good);
    let mut budget = AttackBudget::default();
    let policy = SelectionPolicy {
        audit: AuditPolicy {
            min_rsa_bits: 8,
            ..AuditPolicy::default()
        },
        require_parity: false,
    };
    let (rep, sel) = select_key(
        &[KeyCandidate {
            id: "bad-dp".to_string(),
            target: ConcreteTarget::RsaKey(key),
        }],
        &policy,
        &mut budget,
    );
    assert_eq!(sel.selected, None);
    assert!(rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));
}

#[test]
fn fam31_duplicate_rsa_moduli_warn_not_key_recovery() {
    // DS:EXT-GW5-125: duplicate moduli [n, n] yield W_KEY_RSA_DUPLICATE, never BRK-RSA-GCD.
    let n = bi("143") * bi("151"); // arbitrary composite
    let mut budget = AttackBudget::default();
    let rep = audit_targets(
        &[ConcreteTarget::RsaModuli(RsaModuliTarget {
            label: Some("dup_moduli".to_string()),
            moduli: vec![n.clone(), n],
        })],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep.witnesses.iter().all(|w| w.attack_id != "BRK-RSA-GCD"));
    assert!(rep.diagnostics.iter().any(|d| d.code == "W_KEY_RSA_DUPLICATE"));
    assert_eq!(rep.verdict, OvenVerdict::BurntWeak);
}

#[test]
fn fam31_unknown_curve_nonce_reuse_and_underdetermined_hnp_refused() {
    // DS:EXT-GW5-158: unknown curve prime q = 2^255 - 19, arbitrary repeated-r samples without pk.
    let q_unknown = (BigInt::one() << 255usize) - BigInt::from(19u32);
    let mut budget = AttackBudget::default();
    let rep_reuse = audit_targets(
        &[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
            label: Some("unknown_curve_fake_reuse".to_string()),
            curve_order_q: q_unknown,
            samples: vec![
                EcdsaSample {
                    r: BigInt::from(7u32),
                    s: BigInt::from(1u32),
                    z: BigInt::from(3u32),
                    leaked_value: None,
                },
                EcdsaSample {
                    r: BigInt::from(7u32),
                    s: BigInt::from(2u32),
                    z: BigInt::from(5u32),
                    leaked_value: None,
                },
            ],
            leaked_msb_bits: None,
            leaked_lsb_bits: None,
            public_key: None,
            bkz_block_size: None,
        })],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep_reuse.witnesses.is_empty());
    assert_ne!(rep_reuse.verdict, OvenVerdict::Baked);
    assert!(rep_reuse.diagnostics.iter().any(|d| d.code == "W_KEY_EC_UNVERIFIED"));

    // DS:EXT-GW5-201: 2 samples * 1 leaked bit < 256-bit order without pk must skip.
    let ord = p256_order();
    let mut budget = AttackBudget::default();
    let rep_hnp = audit_targets(
        &[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
            label: Some("underdetermined_hnp".to_string()),
            curve_order_q: ord,
            samples: vec![
                EcdsaSample {
                    r: BigInt::from(12345u32),
                    s: BigInt::from(67891u32),
                    z: BigInt::from(11111u32),
                    leaked_value: Some(BigInt::from(0u32)),
                },
                EcdsaSample {
                    r: BigInt::from(54321u32),
                    s: BigInt::from(98765u32),
                    z: BigInt::from(22222u32),
                    leaked_value: Some(BigInt::from(0u32)),
                },
            ],
            leaked_msb_bits: Some(1),
            leaked_lsb_bits: None,
            public_key: None,
            bkz_block_size: None,
        })],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep_hnp.witnesses.is_empty());
    assert_eq!(rep_hnp.verdict, OvenVerdict::Underbaked);
}

#[test]
fn fam31_composite_dlp_composite_ec_order_and_rsa_cube_rejected() {
    // DS:EXT-GW5-43 & Kimi:RT-4-7: composite DLP modulus with bogus order must be rejected.
    let p_comp = BigInt::from(15u32) * BigInt::from(1_000_003u32);
    let bogus_order = (BigInt::one() << 255usize) - BigInt::from(19u32);
    let mut budget = AttackBudget::default();
    let (rep_dlp, sel_dlp) = select_key(
        &[KeyCandidate {
            id: "composite-dlp".to_string(),
            target: ConcreteTarget::DiscreteLog(DiscreteLogTarget {
                label: Some("composite-dlp".to_string()),
                g: BigInt::from(2u32),
                h: BigInt::from(4u32),
                p: p_comp,
                order: Some(bogus_order),
                order_bound: None,
            }),
        }],
        &SelectionPolicy::default(),
        &mut budget,
    );
    assert_eq!(sel_dlp.selected, None);
    assert!(rep_dlp.diagnostics.iter().any(|d| d.code == "W_KEY_DLOG_INVALID"));
    assert_ne!(rep_dlp.verdict, OvenVerdict::Baked);

    // DS:EXT-GW5-63: composite ECDSA curve_order_q must be rejected.
    let comp_q = bi("0x100000000000000000000000000000001") * bi("3");
    let mut budget = AttackBudget::default();
    let (rep_ec, sel_ec) = select_key(
        &[KeyCandidate {
            id: "composite-ec".to_string(),
            target: ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
                label: Some("composite-ec".to_string()),
                curve_order_q: comp_q,
                samples: vec![],
                leaked_msb_bits: None,
                leaked_lsb_bits: None,
                public_key: None,
                bkz_block_size: None,
            }),
        }],
        &SelectionPolicy::default(),
        &mut budget,
    );
    assert_eq!(sel_ec.selected, None);
    assert!(rep_ec.diagnostics.iter().any(|d| d.code == "W_KEY_EC_INVALID"));

    // Kimi:RT-1-14: RSA n = p^3 rejected in both audit and select_key.
    let p_cube_base = bi("1000003");
    let n_cube = &p_cube_base * &p_cube_base * &p_cube_base;
    let mut budget = AttackBudget::default();
    let (rep_cube, sel_cube) = select_key(
        &[KeyCandidate {
            id: "rsa-cube".to_string(),
            target: ConcreteTarget::RsaKey(RsaKeyTarget::public(n_cube, BigInt::from(65537u32))),
        }],
        &SelectionPolicy {
            audit: AuditPolicy {
                min_rsa_bits: 32,
                ..AuditPolicy::default()
            },
            require_parity: false,
        },
        &mut budget,
    );
    assert_eq!(sel_cube.selected, None);
    assert!(rep_cube.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-INVALID"));
}

#[test]
fn fam31_vacuous_lwe_rejected() {
    // DS:EXT-GW5-94: q=101, error_bound=50 => 2*50 + 1 == 101 >= 101 (vacuous).
    let mut budget = AttackBudget::default();
    let rep = audit_targets(
        &[ConcreteTarget::SmallLwe(SmallLweTarget {
            label: Some("vacuous".to_string()),
            a: vec![vec![BigInt::from(1u32)], vec![BigInt::from(2u32)]],
            b: vec![BigInt::from(42u32), BigInt::from(77u32)],
            q: BigInt::from(101u32),
            error_bound: Some(BigInt::from(50u32)),
            secret_bound: None,
            block_size: None,
        })],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep.witnesses.is_empty());
    assert!(rep.diagnostics.iter().any(|d| d.code == "W_KEY_LWE_INVALID"));
}

// ---------------------------------------------------------------------------
// FAM-32 (`proto_falsify.rs`)
// ---------------------------------------------------------------------------

#[test]
fn fam32_u128_modulus_nonce_algebra_no_panic() {
    // DS:EXT-GW5-163: modulus 2^64 must not truncate to 0 or panic.
    let src = r#"
level L1
fn resp(sk: Int, r: Int) -> (Int, Int):
  r = 7
  a = (sk + r) % 18446744073709551616
  b = (2 * sk + r) % 18446744073709551616
  return (a, b)
"#;
    let rep = run_l1(src);
    assert!(
        !rep.diagnostics.iter().any(|d| d.code == "E_INTERNAL_ERROR"),
        "u128 modulus nonce algebra must not emit internal errors: {:?}",
        rep.diagnostics
    );
    assert_ne!(
        rep.verdict,
        OvenVerdict::Raw,
        "valid u128 modulus function must not fail as Raw: {rep:?}"
    );
}

#[test]
fn fam32_active_game_probes_rt_4_5_and_controls() {
    // C03: fixed Schnorr signing nonce.
    let c03 = r#"
level L1
scheme SchnorrFixed is Sig:
  fn sign(sk: Int, msg: Int, q: Int, g: Int, p: Int) -> (Int, Int):
    k = 1337
    R = (g * k) % p
    e = (R + msg) % q
    s = (k + e * sk) % q
    return (R, s)
"#;
    let r_c03 = run_l1(c03);
    assert!(
        r_c03
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-SIG-NONCE-REUSE" && w.reexecuted_verified),
        "expected BRK-SIG-NONCE-REUSE, got {:?}",
        r_c03.witnesses
    );

    // Control: nonce depends on both key and msg.
    let c03_ok = r#"
level L1
scheme SchnorrKeyMsg is Sig:
  fn sign(sk: Int, msg: Int, q: Int, g: Int, p: Int) -> (Int, Int):
    k = (sk * 7 + msg * 13 + 3) % q
    R = (g * k) % p
    e = (R + msg) % q
    s = (k + e * sk) % q
    return (R, s)
"#;
    let r_c03_ok = run_l1(c03_ok);
    assert!(
        r_c03_ok
            .witnesses
            .iter()
            .all(|w| w.attack_id != "BRK-SIG-NONCE-REUSE")
    );

    // C06: CTR fixed IV across encrypt calls.
    let c06 = r#"
level L1
fn ctr_prf(k: Bits(64), nonce: Bits(64), ctr: Bits(64)) -> Bits(64):
  return k xor nonce xor ctr

scheme CTR_Reuse is SymEnc:
  fn keygen() -> Bits(64):
    k <-$ Bits(64)
    return k
  fn encrypt(pt: Bits(64), k: Bits(64)) -> Bits(64):
    iv = 0:64
    ks = ctr_prf(k, iv, 1:64)
    return pt xor ks
  fn decrypt(ct: Bits(64), k: Bits(64)) -> Bits(64):
    iv = 0:64
    ks = ctr_prf(k, iv, 1:64)
    return ct xor ks
"#;
    let r_c06 = run_l1(c06);
    assert!(
        r_c06
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-25" && w.reexecuted_verified),
        "expected BRK-25, got {:?}",
        r_c06.witnesses
    );

    // G20: degenerate KEM with pk == sk.
    let g20 = r#"
level L1
scheme BadKEM is KEM:
  fn keygen() -> (Bits(128), Bits(128)):
    sk <-$ Bits(128)
    return (sk, sk)
  fn encaps(pk: Bits(128)) -> (Bits(128), Bits(128)):
    m <-$ Bits(128)
    c = m xor pk
    ss = SHA256(m)[0..16]
    return (c, ss)
  fn decaps(c: Bits(128), sk: Bits(128)) -> Bits(128):
    m = c xor sk
    return SHA256(m)[0..16]
"#;
    let r_g20 = run_l1(g20);
    assert!(
        r_g20
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-KEM-PK-EQ-SK" && w.reexecuted_verified),
        "expected BRK-KEM-PK-EQ-SK, got {:?}",
        r_g20.witnesses
    );

    // C09: AEAD ignoring AAD.
    let c09 = r#"
level L1
module AEAD_Bad:
  fn seal(k_enc: Bits(128), k_mac: Bits(128), nonce: Bits(96), pt: Bytes, aad: Bytes) -> (Bytes, Bytes):
    ks = SHA256(k_enc || nonce)
    ct = pt xor ks
    tag = HMAC_SHA256(k_mac, nonce || ct)
    return (ct, tag)
  fn open(k_enc: Bits(128), k_mac: Bits(128), nonce: Bits(96), ct: Bytes, tag: Bytes, aad: Bytes) -> Bytes:
    expected = HMAC_SHA256(k_mac, nonce || ct)
    assert(tag == expected)
    ks = SHA256(k_enc || nonce)
    return ct xor ks
"#;
    let r_c09 = run_l1(c09);
    assert!(
        r_c09
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-AEAD-IGNORE-AAD" && w.reexecuted_verified),
        "expected BRK-AEAD-IGNORE-AAD, got {:?}",
        r_c09.witnesses
    );

    // Control: AEAD binding AAD properly must NOT trigger BRK-AEAD-IGNORE-AAD.
    let c09_ok = r#"
level L1
module AEAD_Good:
  fn seal(k_enc: Bits(128), k_mac: Bits(128), nonce: Bits(96), pt: Bytes, aad: Bytes) -> (Bytes, Bytes):
    ks = SHA256(k_enc || nonce)
    ct = pt xor ks
    tag = HMAC_SHA256(k_mac, nonce || ct || aad)
    return (ct, tag)
  fn open(k_enc: Bits(128), k_mac: Bits(128), nonce: Bits(96), ct: Bytes, tag: Bytes, aad: Bytes) -> Bytes:
    expected = HMAC_SHA256(k_mac, nonce || ct || aad)
    assert(tag == expected)
    ks = SHA256(k_enc || nonce)
    return ct xor ks
"#;
    let r_c09_ok = run_l1(c09_ok);
    assert!(
        r_c09_ok
            .witnesses
            .iter()
            .all(|w| w.attack_id != "BRK-AEAD-IGNORE-AAD")
    );
}

#[test]
fn fam32_weak_fs_not_hidden_by_unrelated_assert_and_party_scoping() {
    // DS:EXT-GW5-228: assert(true) must NOT suppress PROTO-FROZEN-HEART.
    let weak_fs = r#"
level L1
fn weak_fs_assert(g: Int, pk: Int, r: Int, sk: Int) -> Map:
  assert(true)
  R = g ^ r
  c = H(R, g)
  z = (r + c * sk) % 1000003
  return {"R": R, "z": z}
"#;
    let r_fs = run_l1(weak_fs);
    assert!(
        r_fs.witnesses.iter().any(|w| w.attack_id == "PROTO-FROZEN-HEART"),
        "expected PROTO-FROZEN-HEART despite assert(true), got {:?}",
        r_fs.witnesses
    );

    // DS:EXT-GW5-77: P and V sampling same-named local `r` must NOT trigger NONCE-REUSE.
    let two_party = r#"
level L1
protocol TwoPartyNonces
  parties: P, V
:
  round 1:
    P:
      r <-$ Z_q
      A = g ^ r
    P -> V: A
    V:
      r <-$ Z_q
      B = g ^ r
    V -> P: B
"#;
    let r_tp = run_l1(two_party);
    assert!(
        r_tp.witnesses.iter().all(|w| w.attack_id != "NONCE-REUSE"),
        "distinct parties sampling `r` must not trigger NONCE-REUSE: {:?}",
        r_tp.witnesses
    );

    // Q3.8:EXT-GW5-15: nonce-first user scheme must still flag hoisted nonce reuse.
    let nonce_first = r#"
level L1
module Weird:
  fn encrypt(nonce: Bits(64), key: Bits(64), msg: Bits(64)) -> Bits(64):
    return msg xor key xor nonce

fn use_hoisted(key: Bits(64), msgs: List(Bits(64))) -> List(Bits(64)):
  n <-$ Bits(64)
  out = []
  for m in msgs:
    c = Weird.encrypt(n, key, m)
    out = out + [c]
  return out
"#;
    let r_nf = run_l1(nonce_first);
    assert!(
        r_nf.witnesses.iter().any(|w| w.attack_id == "NONCE-REUSE"),
        "hoisted nonce in slot 0 must trigger NONCE-REUSE: {:?}",
        r_nf.witnesses
    );
}

// ---------------------------------------------------------------------------
// FAM-34 (`reduction_falsify.rs`)
// ---------------------------------------------------------------------------

#[test]
fn fam34_injective_tuple_keys_dedup_sets_and_ring_arithmetic() {
    // DS:EXT-GW5-114: ("a", "b") vs ("a\", \"b",) must NOT collide!
    let tuple_collide = r#"
level L2
game G0:
  return ("a", "b")
game G1:
  return ("a\", \"b",)
theorem t_tuple_collision
  claim: G0 ~=_s G1
  bound: 0
"#;
    let r_tup = run_l1(tuple_collide);
    assert_eq!(r_tup.verdict, OvenVerdict::Burnt);
    assert!(r_tup.diagnostics.iter().any(|d| d.code == "E_REDUCTION_FALSIFIED"));

    // DS:EXT-GW5-90: {0, 0, 1} == {0, 1} after set deduplication.
    let dup_set = r#"
level L2
game G0:
  x <-$ uniform({0, 0, 1})
  return x
game G1:
  x <-$ uniform({0, 1})
  return x
theorem t_dup_set
  claim: G0 ~=_s G1
  bound: 0
"#;
    let r_set = run_l1(dup_set);
    assert!(r_set.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"));

    // Kimi:RT-3-13: Z(5) modular bijections have TVD 0.
    let z5_bijections = r#"
level L2
game G0:
  x <-$ Z(5)
  return x
game G1:
  x <-$ Z(5)
  return x + 1
game G2:
  x <-$ Z(5)
  return -x
game G3:
  x <-$ Z(5)
  return 2 * x
theorem t_z5_add
  claim: G0 ~=_s G1
  bound: 0
theorem t_z5_neg
  claim: G0 ~=_s G2
  bound: 0
theorem t_z5_mul
  claim: G0 ~=_s G3
  bound: 0
"#;
    let r_z5 = run_l1(z5_bijections);
    assert!(
        r_z5.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "Z(5) bijections must have TVD 0: {:?}",
        r_z5.diagnostics
    );
}

#[test]
fn fam34_scope_if_negl_const_and_pow_laws() {
    // DS:EXT-GW5-71: module-local games M.G / M.H shadow top-level G / H.
    let scoped = r#"
level L2
game G:
  return 0
game H:
  return 1
module M:
  game G:
    return 1
  game H:
    return 1
  theorem t_scope
    claim: G ~=_s H
    bound: 0
"#;
    let r_scope = run_l1(scoped);
    assert!(r_scope.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"));

    // DS:EXT-GW5-123: `if false then 1 else 0` evaluates to 0.
    let if_loss = r#"
level L2
game G0:
  return 0
game G1:
  return 0
theorem t_if_loss
  claim: G0 ~=_s G1
  bound: 0
proof:
  G0 ~> G1 by stat_tvd | loss: if false then 1 else 0
"#;
    let r_if = run_l1(if_loss);
    assert!(r_if.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"));

    // DS:EXT-GW5-39: `my_negl_budget = 1/2` is NOT `negl` (0).
    let negl_name = r#"
level L2
const my_negl_budget = 1 / 2
game G0:
  return 0
game G1:
  return 0
theorem t_negl_name
  claim: G0 ~=_s G1
  bound: my_negl_budget
proof:
  G0 ~> G1 by stat_tvd | loss: 1 / 4
"#;
    let r_negl = run_l1(negl_name);
    assert!(r_negl.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"));

    // DS:EXT-GW5-72 & Kimi:RT-3-5: const substitution, exponent law, and 0^sym fail-closed.
    let pow_law = r#"
level L2
const q = 3
const a = 2
const b = 5
const Z = 0
game G0:
  return 0
game G1:
  return 0
theorem t_pow_const
  claim: G0 ~=_s G1
  bound: 0
proof:
  G0 ~> G1 by stat_tvd | loss: q^(a + b) - q^a * q^b
theorem t_pow_sym
  claim: G0 ~=_s G1
  bound: 0
proof:
  G0 ~> G1 by stat_tvd | loss: x^(y + z) - x^y * x^z
theorem t_zero_pow
  claim: G0 ~=_s G1
  bound: 0
proof:
  G0 ~> G1 by stat_tvd | loss: Z ^ q_H
"#;
    let r_pow = run_l1(pow_law);
    assert!(
        r_pow.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "expected no false E_REDUCTION_FALSIFIED: {:?}",
        r_pow.diagnostics
    );
}

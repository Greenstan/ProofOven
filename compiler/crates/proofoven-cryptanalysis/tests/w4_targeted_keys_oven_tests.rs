//! Comprehensive Wave W4-A3 regression tests for `targeted.rs`,
//! `targeted_keys.rs`, and `targeted_oven.rs` covering both false-negative
//! (0 FN) and false-positive (0 FP) cases for every finding in scope.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use proofoven_cryptanalysis::targeted::{
    audit_targets, batch_gcd_shared_factors, parse_bigint, parse_targets_json, select_key,
    AttackBudget, AuditPolicy, CheckStatus, ConcreteTarget, CustomSBoxTarget, DiscreteLogTarget,
    EcdsaHnpTarget, EcdsaPublicKey, EcdsaSample, KeyCandidate, PartialPrimeHint,
    RsaBroadcastTarget, RsaCommonModulusTarget, RsaCongruence, RsaKeyTarget, RsaModuliTarget,
    SelectionPolicy, SmallLweTarget,
};
use proofoven_cryptanalysis::targeted_keys::{load_rsa_key_file, parse_rsa_key_text, parse_rsa_keys_text};
use proofoven_cryptanalysis::targeted_oven::{
    extract_targets_from_oven, parse_trace_jsonl, targets_from_views_and_trace,
};
use proofoven_eval::EvalOptions;
use proofoven_ir::OvenVerdict;
use proofoven_syntax::parse as parse_file;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Instant;

fn bi(s: &str) -> BigInt {
    parse_bigint(s).expect("valid bigint literal")
}

fn mod_norm(a: &BigInt, n: &BigInt) -> BigInt {
    let r = a % n;
    if r < BigInt::zero() { r + n } else { r }
}

fn mod_inv(a: &BigInt, n: &BigInt) -> Option<BigInt> {
    let eg = mod_norm(a, n).extended_gcd(n);
    if eg.gcd.is_one() {
        Some(mod_norm(&eg.x, n))
    } else {
        None
    }
}

fn lcm_big(a: &BigInt, b: &BigInt) -> BigInt {
    (a / a.gcd(b)) * b
}

fn w4_fixture_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../specs/17-verified-reliability/oracles/fixtures/w4")
        .join(name)
}

fn audit_one(target: ConcreteTarget) -> proofoven_cryptanalysis::ConcreteAuditReport {
    let mut budget = AttackBudget::default();
    audit_targets(&[target], &AuditPolicy::default(), &mut budget)
}

fn temp_file(name: &str, bytes: &[u8]) -> PathBuf {
    let dir = std::env::temp_dir()
        .join("proofoven_w4_a3_tests")
        .join(format!("{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join(name);
    std::fs::write(&path, bytes).expect("write temp file");
    path
}

// ---------------------------------------------------------------------------
// Minimal DER / base64 / OpenSSH encoders for self-contained key tests
// ---------------------------------------------------------------------------

fn der_tlv(tag: u8, content: &[u8]) -> Vec<u8> {
    let mut v = vec![tag];
    if content.len() < 128 {
        v.push(content.len() as u8);
    } else if content.len() < 256 {
        v.extend([0x81, content.len() as u8]);
    } else {
        v.extend([0x82, (content.len() >> 8) as u8, content.len() as u8]);
    }
    v.extend_from_slice(content);
    v
}

fn der_int(x: &BigInt) -> Vec<u8> {
    let bytes = x.to_bytes_be().1;
    let mut content = Vec::new();
    if bytes.is_empty() || bytes[0] & 0x80 != 0 {
        content.push(0);
    }
    content.extend(bytes);
    der_tlv(0x02, &content)
}

fn der_seq(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut content = Vec::new();
    for p in parts {
        content.extend_from_slice(p);
    }
    der_tlv(0x30, &content)
}

fn b64_encode(bytes: &[u8]) -> String {
    const T: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [
            chunk[0],
            *chunk.get(1).unwrap_or(&0),
            *chunk.get(2).unwrap_or(&0),
        ];
        out.push(T[(b[0] >> 2) as usize] as char);
        out.push(T[(((b[0] & 3) << 4) | (b[1] >> 4)) as usize] as char);
        out.push(if chunk.len() > 1 {
            T[(((b[1] & 15) << 2) | (b[2] >> 6)) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            T[(b[2] & 63) as usize] as char
        } else {
            '='
        });
    }
    out
}

fn ssh_push_str(buf: &mut Vec<u8>, s: &[u8]) {
    buf.extend((s.len() as u32).to_be_bytes());
    buf.extend_from_slice(s);
}

fn ssh_push_mpint(buf: &mut Vec<u8>, x: &BigInt) {
    let mut b = x.to_bytes_be().1;
    if b.first().is_some_and(|v| v & 0x80 != 0) {
        b.insert(0, 0);
    }
    ssh_push_str(buf, &b);
}

fn make_openssh_private_pem(
    n: &BigInt,
    e: &BigInt,
    d: &BigInt,
    iqmp: &BigInt,
    p: &BigInt,
    q: &BigInt,
    raw_mpint_p: Option<&[u8]>,
) -> String {
    let mut priv_blob = Vec::new();
    priv_blob.extend(0x11223344u32.to_be_bytes());
    priv_blob.extend(0x11223344u32.to_be_bytes());
    ssh_push_str(&mut priv_blob, b"ssh-rsa");
    ssh_push_mpint(&mut priv_blob, n);
    ssh_push_mpint(&mut priv_blob, e);
    ssh_push_mpint(&mut priv_blob, d);
    ssh_push_mpint(&mut priv_blob, iqmp);
    if let Some(raw_p) = raw_mpint_p {
        ssh_push_str(&mut priv_blob, raw_p);
    } else {
        ssh_push_mpint(&mut priv_blob, p);
    }
    ssh_push_mpint(&mut priv_blob, q);
    ssh_push_str(&mut priv_blob, b"");

    let mut pub_blob = Vec::new();
    ssh_push_str(&mut pub_blob, b"ssh-rsa");
    ssh_push_mpint(&mut pub_blob, e);
    ssh_push_mpint(&mut pub_blob, n);

    let mut outer = Vec::new();
    outer.extend_from_slice(b"openssh-key-v1\0");
    ssh_push_str(&mut outer, b"none");
    ssh_push_str(&mut outer, b"none");
    ssh_push_str(&mut outer, b"");
    outer.extend(1u32.to_be_bytes());
    ssh_push_str(&mut outer, &pub_blob);
    ssh_push_str(&mut outer, &priv_blob);

    format!(
        "-----BEGIN OPENSSH PRIVATE KEY-----\n{}\n-----END OPENSSH PRIVATE KEY-----\n",
        b64_encode(&outer)
    )
}

// ---------------------------------------------------------------------------
// Pure-Rust secp256k1 helper for test vectors (R4-CA-03)
// ---------------------------------------------------------------------------

fn secp256k1_add(
    a: Option<(BigInt, BigInt)>,
    b: Option<(BigInt, BigInt)>,
    p: &BigInt,
) -> Option<(BigInt, BigInt)> {
    let Some((x1, y1)) = a else { return b };
    let Some((x2, y2)) = b else { return Some((x1, y1)) };
    if x1 == x2 {
        if mod_norm(&(&y1 + &y2), p).is_zero() {
            return None;
        }
        let m = mod_norm(
            &(BigInt::from(3u32) * &x1 * &x1 * mod_inv(&(BigInt::from(2u32) * &y1), p)?),
            p,
        );
        let x3 = mod_norm(&(&m * &m - &x1 - &x2), p);
        let y3 = mod_norm(&(&m * (&x1 - &x3) - &y1), p);
        Some((x3, y3))
    } else {
        let m = mod_norm(&((&y2 - &y1) * mod_inv(&(&x2 - &x1), p)?), p);
        let x3 = mod_norm(&(&m * &m - &x1 - &x2), p);
        let y3 = mod_norm(&(&m * (&x1 - &x3) - &y1), p);
        Some((x3, y3))
    }
}

fn secp256k1_mul_g(k: &BigInt) -> (BigInt, BigInt) {
    let p = bi("0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f");
    let gx = bi("0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
    let gy = bi("0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8");
    let mut s = k.clone();
    let mut acc = None;
    let mut add = Some((gx, gy));
    while !s.is_zero() {
        if s.is_odd() {
            acc = secp256k1_add(acc, add.clone(), &p);
        }
        add = secp256k1_add(add.clone(), add, &p);
        s >>= 1usize;
    }
    acc.expect("non-zero point")
}

// ---------------------------------------------------------------------------
// R3-TRG-01: Invalid / broken key rejection & select_key ordering
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_01_broken_rsa_and_invalid_keys_never_win_select_key() {
    let raw = std::fs::read_to_string(w4_fixture_path("w4_11_rsa_broken_key_select.json"))
        .expect("read w4_11 fixture");
    let targets = parse_targets_json(&raw).expect("parse w4_11");
    assert_eq!(targets.len(), 3);

    // Check both forward and reversed orderings.
    for reversed in [false, true] {
        let mut cands: Vec<KeyCandidate> = targets
            .iter()
            .enumerate()
            .map(|(i, t)| KeyCandidate {
                id: t.target_name(&format!("k{i}")),
                target: t.clone(),
            })
            .collect();
        if reversed {
            cands.reverse();
        }
        let mut budget = AttackBudget::default();
        let (rep, sel) = select_key(&cands, &SelectionPolicy::default(), &mut budget);
        assert_eq!(sel.selected.as_deref(), Some("healthy-rsa-2049"), "reversed={reversed}");
        assert!(sel.rejected.iter().any(|r| r.id == "negative-n-3072"));
        assert!(sel.rejected.iter().any(|r| r.id == "e-equals-1-2050"));
        assert!(rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-INVALID"));
    }

    // Negative DLP, negative ECDSA, tiny 16-bit ECDSA order must all be rejected.
    let bad_cands = vec![
        KeyCandidate {
            id: "neg-dlp".to_string(),
            target: ConcreteTarget::DiscreteLog(DiscreteLogTarget {
                label: Some("neg-dlp".to_string()),
                g: bi("2"),
                h: bi("4"),
                p: -(BigInt::one() << 1024usize),
                order: None,
                order_bound: None,
            }),
        },
        KeyCandidate {
            id: "neg-ec".to_string(),
            target: ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
                label: Some("neg-ec".to_string()),
                curve_order_q: -(BigInt::one() << 512usize),
                samples: vec![],
                leaked_msb_bits: None,
                leaked_lsb_bits: None,
                public_key: None,
                bkz_block_size: None,
            }),
        },
        KeyCandidate {
            id: "tiny-ec-16".to_string(),
            target: ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
                label: Some("tiny-ec-16".to_string()),
                curve_order_q: bi("65537"),
                samples: vec![],
                leaked_msb_bits: None,
                leaked_lsb_bits: None,
                public_key: None,
                bkz_block_size: None,
            }),
        },
    ];
    let mut budget = AttackBudget::default();
    let (rep, sel) = select_key(&bad_cands, &SelectionPolicy::default(), &mut budget);
    assert!(sel.selected.is_none());
    assert_eq!(sel.rejected.len(), 3);
    assert_ne!(rep.verdict, OvenVerdict::Baked);
    assert!(rep.diagnostics.iter().any(|d| d.code == "W_KEY_EC_SMALL"));
    assert!(rep.diagnostics.iter().any(|d| d.code == "W_KEY_EC_INVALID"));
    assert!(rep.diagnostics.iter().any(|d| d.code == "W_KEY_DLOG_INVALID"));

    // 2-prime RSA with gcd(e, lcm(p-1, q-1)) != 1 must emit BRK-RSA-CRT.
    let p_bad = bi("10009"); // p_bad - 1 = 10008 divisible by 3
    let q_bad = bi("10037");
    let mut bad_e = RsaKeyTarget::public(&p_bad * &q_bad, bi("3"));
    bad_e.p = Some(p_bad);
    bad_e.q = Some(q_bad);
    let rep_e = audit_one(ConcreteTarget::RsaKey(bad_e));
    assert!(rep_e.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));

    // Malformed targets across other kinds must never fail open as Baked.
    assert_ne!(
        audit_one(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
            label: None,
            e: 1,
            pairs: vec![],
        }))
        .verdict,
        OvenVerdict::Baked
    );
    assert_ne!(
        audit_one(ConcreteTarget::RsaCommonModulus(RsaCommonModulusTarget {
            label: None,
            n: bi("0"),
            c1: bi("1"),
            e1: bi("3"),
            c2: bi("1"),
            e2: bi("5"),
        }))
        .verdict,
        OvenVerdict::Baked
    );
    assert_ne!(
        audit_one(ConcreteTarget::SmallLwe(SmallLweTarget {
            label: None,
            a: vec![],
            b: vec![],
            q: bi("17"),
            error_bound: None,
            secret_bound: None,
            block_size: None,
        }))
        .verdict,
        OvenVerdict::Baked
    );
    assert_ne!(
        audit_one(ConcreteTarget::CustomSBox(CustomSBoxTarget {
            label: None,
            name: "tiny".to_string(),
            table: vec![0, 1],
            rounds: None,
            branch_number: None,
        }))
        .verdict,
        OvenVerdict::Baked
    );
}

// ---------------------------------------------------------------------------
// R3-TRG-02: Batch GCD triangle, duplicates, poisoned batch & 0-FP coprime
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_02_batch_gcd_triangle_duplicates_poison_and_coprime() {
    let raw = std::fs::read_to_string(w4_fixture_path("w4_12_batch_gcd_triangle.json"))
        .expect("read w4_12 fixture");
    let targets = parse_targets_json(&raw).expect("parse w4_12");
    let rep = audit_one(targets[0].clone());
    let gcd_w: Vec<_> = rep
        .witnesses
        .iter()
        .filter(|w| w.attack_id == "BRK-RSA-GCD" && w.reexecuted_verified)
        .collect();
    assert_eq!(gcd_w.len(), 3, "all 3 triangle moduli must be broken: {:?}", rep.witnesses);

    // Cross-target audit_targets triangle.
    let ConcreteTarget::RsaModuli(tri) = &targets[0] else {
        panic!("expected rsa_moduli");
    };
    let rsa_keys: Vec<ConcreteTarget> = tri
        .moduli
        .iter()
        .enumerate()
        .map(|(i, m)| {
            let mut k = RsaKeyTarget::public(m.clone(), bi("65537"));
            k.label = Some(format!("tri_{i}"));
            ConcreteTarget::RsaKey(k)
        })
        .collect();
    let mut budget = AttackBudget::default();
    let cross_rep = audit_targets(&rsa_keys, &AuditPolicy::default(), &mut budget);
    assert_eq!(
        cross_rep
            .targets
            .iter()
            .filter(|rep| rep
                .checks
                .iter()
                .any(|c| c.name == "RSA cross-target batch-GCD"
                    && matches!(&c.status, proofoven_cryptanalysis::targeted::CheckStatus::Broken { attack_id } if attack_id == "BRK-RSA-GCD")))
            .count(),
        3
    );

    // Duplicates [n, n] emit W_KEY_RSA_DUPLICATE warning (DS:EXT-GW5-125: gcd(n, n) == n is not a factor).
    let dup_n = bi("1000003") * bi("1000033");
    let dup_rep = audit_one(ConcreteTarget::RsaModuli(RsaModuliTarget {
        label: Some("dups".to_string()),
        moduli: vec![dup_n.clone(), dup_n.clone()],
    }));
    assert_eq!(
        dup_rep
            .witnesses
            .iter()
            .filter(|w| w.attack_id == "BRK-RSA-GCD")
            .count(),
        0
    );
    assert!(
        dup_rep.targets[0]
            .checks
            .iter()
            .any(|c| matches!(&c.status, proofoven_cryptanalysis::targeted::CheckStatus::Warning { code } if code == "W_KEY_RSA_DUPLICATE")),
        "expected W_KEY_RSA_DUPLICATE for identical RSA moduli: {:?}",
        dup_rep.targets[0].checks
    );

    // Poisoned batch containing `1` still breaks shared-prime moduli and warns.
    let p1 = bi("1000003");
    let p2 = bi("1000033");
    let p3 = bi("1000037");
    let poison_rep = audit_one(ConcreteTarget::RsaModuli(RsaModuliTarget {
        label: Some("poison".to_string()),
        moduli: vec![&p1 * &p2, &p1 * &p3, bi("1")],
    }));
    assert_eq!(
        poison_rep
            .witnesses
            .iter()
            .filter(|w| w.attack_id == "BRK-RSA-GCD")
            .count(),
        2
    );
    assert!(poison_rep.diagnostics.iter().any(|d| d.code == "W_KEY_RSA_INVALID"));

    // Negative (0 FP): pairwise-coprime moduli return None / 0 witnesses.
    let coprime = vec![
        bi("1000003") * bi("1000033"),
        bi("1000037") * bi("1000039"),
        bi("1000081") * bi("1000099"),
    ];
    assert!(batch_gcd_shared_factors(&coprime).iter().all(Option::is_none));
    let clean_rep = audit_one(ConcreteTarget::RsaModuli(RsaModuliTarget {
        label: Some("clean".to_string()),
        moduli: coprime,
    }));
    assert!(clean_rep.witnesses.is_empty());
}

// ---------------------------------------------------------------------------
// R3-TRG-03: ECDSA low-S nonce reuse & Schnorr verification (0 FN + 0 FP)
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_03_ecdsa_low_s_nonce_reuse_and_schnorr_guards() {
    let raw = std::fs::read_to_string(w4_fixture_path("w4_13_ecdsa_low_s_nonce_reuse.json"))
        .expect("read w4_13 fixture");
    let targets = parse_targets_json(&raw).expect("parse w4_13");
    let expected_sk = "0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0";

    // With public_key (fixture verbatim).
    let rep_pk = audit_one(targets[0].clone());
    let w = rep_pk
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-ECDSA-HNP")
        .expect("low-S with pk must recover secret");
    assert!(w.reexecuted_verified);
    let expected_sk_fmt = format!("sk={expected_sk}");
    assert_eq!(w.recovered_secret.as_deref(), Some(expected_sk_fmt.as_str()));

    // Without public_key: P-256 curve point check (k*G).x == r still recovers exact sk.
    let mut no_pk = targets[0].clone();
    if let ConcreteTarget::EcdsaHnp(ref mut t) = no_pk {
        t.public_key = None;
    }
    let rep_no_pk = audit_one(no_pk.clone());
    let w2 = rep_no_pk
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-ECDSA-HNP")
        .expect("low-S without pk on P256 must recover exact secret");
    assert!(w2.reexecuted_verified);
    assert_eq!(w2.recovered_secret.as_deref(), Some(expected_sk_fmt.as_str()));

    // Schnorr nonce reuse on P-256 with hash-based r (not (k*G).x) and NO public_key:
    // must NOT fabricate a wrong ECDSA secret!
    let q = proofoven_eval::stdlib::crypto::ec_order_for_curve("P256");
    let d_true = bi(expected_sk);
    let k = bi("0xabcdef0123456789abcdef0123456789abcdef0123456789abcdef01234567");
    let r_hash = bi("0x7777777777777777777777777777777777777777777777777777777777777777");
    let z1 = bi("0x1111111111111111111111111111111111111111111111111111111111111111");
    let z2 = bi("0x2222222222222222222222222222222222222222222222222222222222222222");
    let s1 = mod_norm(&(&k + &z1 * &d_true), &q);
    let s2 = mod_norm(&(&k + &z2 * &d_true), &q);
    let schnorr_no_pk = ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("schnorr_no_pk".to_string()),
        curve_order_q: q.clone(),
        samples: vec![
            EcdsaSample { r: r_hash.clone(), s: s1.clone(), z: z1.clone(), leaked_value: None },
            EcdsaSample { r: r_hash.clone(), s: s2.clone(), z: z2.clone(), leaked_value: None },
        ],
        leaked_msb_bits: None,
        leaked_lsb_bits: None,
        public_key: None,
        bkz_block_size: None,
    });
    assert!(audit_one(schnorr_no_pk).witnesses.is_empty());

    // Schnorr WITH public_key recovers exact d_true!
    let pk = match &targets[0] {
        ConcreteTarget::EcdsaHnp(t) => t.public_key.clone(),
        _ => unreachable!(),
    };
    let schnorr_pk = ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("schnorr_pk".to_string()),
        curve_order_q: q.clone(),
        samples: vec![
            EcdsaSample { r: r_hash.clone(), s: s1, z: z1, leaked_value: None },
            EcdsaSample { r: r_hash, s: s2, z: z2, leaked_value: None },
        ],
        leaked_msb_bits: None,
        leaked_lsb_bits: None,
        public_key: pk,
        bkz_block_size: None,
    });
    let rep_sp = audit_one(schnorr_pk);
    let wsp = rep_sp
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-ECDSA-HNP")
        .expect("schnorr with pk recovers exact sk");
    assert_eq!(wsp.recovered_secret.as_deref(), Some(expected_sk_fmt.as_str()));

    // Negative (0 FP): distinct nonces (different r) produce 0 witnesses.
    let distinct = ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("distinct".to_string()),
        curve_order_q: q,
        samples: vec![
            EcdsaSample { r: bi("0x101"), s: bi("0x202"), z: bi("0x303"), leaked_value: None },
            EcdsaSample { r: bi("0x404"), s: bi("0x505"), z: bi("0x606"), leaked_value: None },
        ],
        leaked_msb_bits: None,
        leaked_lsb_bits: None,
        public_key: None,
        bkz_block_size: None,
    });
    assert!(audit_one(distinct).witnesses.is_empty());
}

// ---------------------------------------------------------------------------
// R3-TRG-04 & R3-TRG-05: Garner CRT formula & owner key-validation mode
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_04_and_05_garner_crt_and_select_key_full_crt() {
    // Valid small CRT key (p=11, q=13, e=7) previously false-positived at probe m=17.
    let p = bi("11");
    let q = bi("13");
    let n = &p * &q;
    let e = bi("7");
    let lcm = lcm_big(&(&p - BigInt::one()), &(&q - BigInt::one()));
    let d = mod_inv(&e, &lcm).unwrap();
    let dp = mod_norm(&d, &(&p - BigInt::one()));
    let dq = mod_norm(&d, &(&q - BigInt::one()));
    let qinv = mod_inv(&q, &p).unwrap();

    let mut small_crt = RsaKeyTarget::public(n.clone(), e.clone());
    small_crt.p = Some(p);
    small_crt.q = Some(q);
    small_crt.d = Some(d);
    small_crt.dp = Some(dp);
    small_crt.dq = Some(dq);
    small_crt.qinv = Some(qinv);
    let rep_small = audit_one(ConcreteTarget::RsaKey(small_crt));
    assert!(
        !rep_small.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"),
        "valid small CRT key must not emit BRK-RSA-CRT: {:?}",
        rep_small.witnesses
    );

    // Healthy 2049-bit full-CRT keypair in select_key mode must be selected cleanly.
    // Use two real 1025-bit probable primes constructed deterministically for test speed.
    let p_big = next_prime(&((BigInt::one() << 1024usize) + (BigInt::one() << 1022usize) + bi("104729")));
    let q_big = next_prime(&((BigInt::one() << 1024usize) + (BigInt::one() << 1020usize) + bi("999999999989")));
    let n_big = &p_big * &q_big;
    let e_big = bi("65537");
    let lcm_big_v = lcm_big(&(&p_big - BigInt::one()), &(&q_big - BigInt::one()));
    let d_big = mod_inv(&e_big, &lcm_big_v).unwrap();
    let dp_big = mod_norm(&d_big, &(&p_big - BigInt::one()));
    let dq_big = mod_norm(&d_big, &(&q_big - BigInt::one()));
    let qinv_big = mod_inv(&q_big, &p_big).unwrap();

    let mut full_crt = RsaKeyTarget::public(n_big.clone(), e_big.clone());
    full_crt.label = Some("healthy-2049-full-crt".to_string());
    full_crt.p = Some(p_big.clone());
    full_crt.q = Some(q_big.clone());
    full_crt.d = Some(d_big.clone());
    full_crt.dp = Some(dp_big.clone());
    full_crt.dq = Some(dq_big.clone());
    full_crt.qinv = Some(qinv_big.clone());

    let p_bad_crt = next_prime(&((BigInt::one() << 1024usize) + (BigInt::one() << 1021usize) + bi("2000003")));
    let q_bad_crt = next_prime(&((BigInt::one() << 1024usize) + (BigInt::one() << 1019usize) + bi("800000000021")));
    let n_bad_crt = &p_bad_crt * &q_bad_crt;
    let lcm_bad_crt = lcm_big(&(&p_bad_crt - BigInt::one()), &(&q_bad_crt - BigInt::one()));
    let d_bad_crt = mod_inv(&e_big, &lcm_bad_crt).unwrap();
    let dp_bad_crt = mod_norm(&d_bad_crt, &(&p_bad_crt - BigInt::one()));
    let dq_bad_crt = mod_norm(&d_bad_crt, &(&q_bad_crt - BigInt::one()));
    let qinv_bad_crt = mod_inv(&q_bad_crt, &p_bad_crt).unwrap();
    let mut bad_crt = RsaKeyTarget::public(n_bad_crt, e_big);
    bad_crt.label = Some("bad-qinv-2049".to_string());
    bad_crt.p = Some(p_bad_crt);
    bad_crt.q = Some(q_bad_crt);
    bad_crt.d = Some(d_bad_crt);
    bad_crt.dp = Some(dp_bad_crt);
    bad_crt.dq = Some(dq_bad_crt);
    bad_crt.qinv = Some(&qinv_bad_crt + BigInt::one());

    let mut budget = AttackBudget::default();
    let (sel_rep, sel) = select_key(
        &[
            KeyCandidate { id: "healthy-2049-full-crt".to_string(), target: ConcreteTarget::RsaKey(full_crt.clone()) },
            KeyCandidate { id: "bad-qinv-2049".to_string(), target: ConcreteTarget::RsaKey(bad_crt) },
        ],
        &SelectionPolicy::default(),
        &mut budget,
    );
    assert_eq!(sel.selected.as_deref(), Some("healthy-2049-full-crt"), "rejected={:?}", sel.rejected);
    assert!(sel.rejected.iter().any(|r| r.id == "bad-qinv-2049"));
    assert!(!sel_rep.targets[0].witnesses.iter().any(|w| {
        w.attack_id == "BRK-RSA-D-LEAK" || w.attack_id == "BRK-RSA-CRT-EXPONENT-LEAK"
    }));
    assert!(sel_rep.targets[1].witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));

    // Direct audit_targets (attacker leak mode) still emits BRK-RSA-D-LEAK.
    let leak_rep = audit_one(ConcreteTarget::RsaKey(full_crt));
    assert!(leak_rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-D-LEAK"));
}

fn next_prime(start: &BigInt) -> BigInt {
    let mut x = start.clone();
    if x.is_even() {
        x += BigInt::one();
    }
    while !proofoven_cryptanalysis::targeted::is_probable_prime(&x) {
        x += BigInt::from(2u32);
    }
    x
}

// ---------------------------------------------------------------------------
// R3-TRG-06: Linear-padded Håstad broadcast Howgrave-Graham bound & dup dedup
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_06_hastad_linear_padded_3_pairs_and_duplicate_dedup() {
    let p1 = next_prime(&((BigInt::one() << 127usize) + bi("101")));
    let q1 = next_prime(&((BigInt::one() << 127usize) + bi("1000003")));
    let p2 = next_prime(&((BigInt::one() << 127usize) + bi("2000003")));
    let q2 = next_prime(&((BigInt::one() << 127usize) + bi("3000017")));
    let p3 = next_prime(&((BigInt::one() << 127usize) + bi("4000037")));
    let q3 = next_prime(&((BigInt::one() << 127usize) + bi("5000011")));
    let n1 = &p1 * &q1;
    let n2 = &p2 * &q2;
    let n3 = &p3 * &q3;

    let coeffs = [(bi("3"), bi("17"), n1), (bi("5"), bi("29"), n2), (bi("7"), bi("43"), n3)];
    let e = 3u32;

    for m_hex in ["0xab", "0xdeadbeef", "0x0123456789abcdef", "0x0123456789abcdef0123456789abcdef"] {
        let t0 = Instant::now();
        let m = bi(m_hex);
        let pairs: Vec<RsaCongruence> = coeffs
            .iter()
            .map(|(a, b, n)| RsaCongruence {
                c: mod_norm(&(a * &m + b), n).modpow(&BigInt::from(e), n),
                n: n.clone(),
                a: Some(a.clone()),
                b: Some(b.clone()),
            })
            .collect();
        let rep = audit_one(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
            label: Some(format!("hastad_{m_hex}")),
            e,
            pairs,
        }));
        eprintln!("hastad {m_hex}: {:?}", t0.elapsed());
        let w = rep
            .witnesses
            .iter()
            .find(|w| w.attack_id == "BRK-RSA-HASTAD")
            .unwrap_or_else(|| panic!("missed linear-padded hastad for m={m_hex}: {:?}", rep.targets[0].checks));
        assert_eq!(w.recovered_secret.as_deref(), Some(format!("m=0x{:x}", m).as_str()));
    }

    // 4-pair broadcast with duplicate modulus [n1, n1, n2, n3] still recovers m.
    let m = bi("0xabcd1234");
    let mut dup_pairs: Vec<RsaCongruence> = coeffs
        .iter()
        .map(|(a, b, n)| RsaCongruence {
            c: mod_norm(&(a * &m + b), n).modpow(&BigInt::from(e), n),
            n: n.clone(),
            a: Some(a.clone()),
            b: Some(b.clone()),
        })
        .collect();
    dup_pairs.insert(1, dup_pairs[0].clone());
    let t_dup = Instant::now();
    let rep_dup = audit_one(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("hastad_dup".to_string()),
        e,
        pairs: dup_pairs,
    }));
    eprintln!("hastad dup: {:?}", t_dup.elapsed());
    assert!(rep_dup.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-HASTAD"));

    // Negative (0 FP): unrelated random ciphertexts recover nothing (use 128-bit
    // moduli so exact BigInt LLL on random unplanted bases finishes quickly).
    let np1 = next_prime(&((BigInt::one() << 63usize) + bi("101")));
    let nq1 = next_prime(&((BigInt::one() << 63usize) + bi("1000003")));
    let np2 = next_prime(&((BigInt::one() << 63usize) + bi("2000003")));
    let nq2 = next_prime(&((BigInt::one() << 63usize) + bi("3000017")));
    let np3 = next_prime(&((BigInt::one() << 63usize) + bi("4000037")));
    let nq3 = next_prime(&((BigInt::one() << 63usize) + bi("5000011")));
    let bogus_pairs = vec![
        RsaCongruence { c: bi("0x1234567890abcdef"), n: &np1 * &nq1, a: Some(bi("3")), b: Some(bi("17")) },
        RsaCongruence { c: bi("0x234567890abcdef1"), n: &np2 * &nq2, a: Some(bi("5")), b: Some(bi("29")) },
        RsaCongruence { c: bi("0x34567890abcdef12"), n: &np3 * &nq3, a: Some(bi("7")), b: Some(bi("43")) },
    ];
    let t_bog = Instant::now();
    let rep_bogus = audit_one(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("bogus".to_string()),
        e,
        pairs: bogus_pairs,
    }));
    eprintln!("hastad bogus (3x128b): {:?}", t_bog.elapsed());
    assert!(!rep_bogus.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-HASTAD"));
}

// ---------------------------------------------------------------------------
// R3-TRG-07: partial_d_msb for FIPS/PKCS#1 d = e^-1 mod lcm(p-1, q-1)
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_07_partial_d_msb_lcm_and_negative() {
    let p = next_prime(&((BigInt::one() << 127usize) + bi("55555")));
    let q = next_prime(&((BigInt::one() << 127usize) + bi("8888888")));
    let n = &p * &q;
    let e = bi("65537");
    let lcm = lcm_big(&(&p - BigInt::one()), &(&q - BigInt::one()));
    let d_lcm = mod_inv(&e, &lcm).unwrap();
    let total_bits = d_lcm.bits() as usize;
    let unknown = 6usize;

    let mut key = RsaKeyTarget::public(n.clone(), e.clone());
    key.partial_d_msb = Some(PartialPrimeHint {
        bits: total_bits - unknown,
        value: &d_lcm >> unknown,
        p_bits: Some(total_bits),
    });
    let rep = audit_one(ConcreteTarget::RsaKey(key));
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-RSA-D-LEAK")
        .unwrap_or_else(|| panic!("missed partial_d_msb mod lcm: {:?}", rep.targets[0].checks));
    assert!(w.recovered_secret.as_deref().unwrap().contains(&format!("d=0x{:x}", d_lcm)));

    // Negative (0 FP): corrupted MSB prefix recovers nothing.
    let mut bad_key = RsaKeyTarget::public(n, e);
    bad_key.partial_d_msb = Some(PartialPrimeHint {
        bits: total_bits - unknown,
        value: (&d_lcm >> unknown) ^ BigInt::from(0xffu32),
        p_bits: Some(total_bits),
    });
    assert!(!audit_one(ConcreteTarget::RsaKey(bad_key))
        .witnesses
        .iter()
        .any(|w| w.attack_id == "BRK-RSA-D-LEAK"));
}

// ---------------------------------------------------------------------------
// R3-TRG-08: DLP explicit order reduction, composite modulus, small subgroup
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_08_dlog_explicit_order_qr_composite_and_small_subgroup() {
    // 1) Smooth prime with quadratic residue g and explicit order = p - 1.
    let mut p_minus_1 = bi("1");
    for f in [2u64, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        p_minus_1 *= BigInt::from(f);
    }
    // Find small multiplier making p prime and divisible by 4.
    let mut p = BigInt::zero();
    for k in 1u64..1000 {
        let cand = &p_minus_1 * BigInt::from(2 * k) + BigInt::one();
        if proofoven_cryptanalysis::targeted::is_probable_prime(&cand) {
            p = cand;
            break;
        }
    }
    assert!(p > BigInt::one());
    let pm1 = &p - BigInt::one();
    let g = bi("4"); // quadratic residue (square of 2) => ord(g) divides (p-1)/2
    let x_true = bi("1234567");
    let h = g.modpow(&x_true, &p);
    let rep_qr = audit_one(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
        label: Some("smooth_qr_explicit_order".to_string()),
        g: g.clone(),
        h: h.clone(),
        p: p.clone(),
        order: Some(pm1.clone()),
        order_bound: None,
    }));
    let w = rep_qr
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-DLP-SMALL")
        .unwrap_or_else(|| panic!("missed smooth QR DLP with explicit order: {:?}", rep_qr.targets[0].checks));
    assert!(w.reexecuted_verified);

    // 2) Composite modulus p = 15, g = 2, h = 8 => x = 3.
    let rep_comp = audit_one(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
        label: Some("composite_15".to_string()),
        g: bi("2"),
        h: bi("8"),
        p: bi("15"),
        order: None,
        order_bound: None,
    }));
    let wc = rep_comp
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-DLP-SMALL")
        .expect("composite DLP 2^3 == 8 mod 15 must be recovered");
    assert_eq!(wc.recovered_secret.as_deref(), Some("x=0x3"));

    // 3) Order-5 small subgroup inside prime p with unfactored large cofactors.
    let r1 = next_prime(&bi("2000003"));
    let r2 = next_prime(&bi("3000017"));
    let mut p_ss = BigInt::zero();
    for m in 1u64..1000 {
        let cand = bi("10") * &r1 * &r2 * BigInt::from(m) + BigInt::one();
        if proofoven_cryptanalysis::targeted::is_probable_prime(&cand) {
            p_ss = cand;
            break;
        }
    }
    let exp_5 = (&p_ss - BigInt::one()) / BigInt::from(5u32);
    let mut g5 = bi("2").modpow(&exp_5, &p_ss);
    let mut base = 3u64;
    while g5.is_one() {
        g5 = BigInt::from(base).modpow(&exp_5, &p_ss);
        base += 1;
    }
    let h5 = g5.modpow(&bi("3"), &p_ss);
    let rep_ss = audit_one(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
        label: Some("order5_subgroup".to_string()),
        g: g5,
        h: h5,
        p: p_ss,
        order: None,
        order_bound: None,
    }));
    let wss = rep_ss
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-DLP-SMALL")
        .expect("order-5 subgroup must be caught");
    assert_eq!(wss.recovered_secret.as_deref(), Some("x=0x3"));

    // Negative (0 FP): h outside prime-order subgroup reports no DLP solution.
    let sp = bi("23"); // safe prime, q = 11
    let g_sub = bi("4"); // order 11
    let h_out = bi("5"); // 5^11 = -1 mod 23
    let rep_out = audit_one(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
        label: Some("outside_subgroup".to_string()),
        g: g_sub,
        h: h_out,
        p: sp,
        order: Some(bi("11")),
        order_bound: None,
    }));
    assert!(rep_out.witnesses.is_empty());
    assert!(rep_out.targets[0]
        .checks
        .iter()
        .any(|c| c.detail.contains("not in the subgroup")));
}

// ---------------------------------------------------------------------------
// R3-TRG-10 (targeted.rs half) & R3-TRG-12
// ---------------------------------------------------------------------------

#[test]
fn r3_trg_10_and_12_sbox_lat_serde_verdict_p_bits_cap_and_common_mod_gcd() {
    // 2-bit and 3-bit identity S-boxes warn on linear bias and TargetAuditReport::verdict() == BurntWeak.
    for (name, table) in [("id2", vec![0u8, 1, 2, 3]), ("id3", vec![0u8, 1, 2, 3, 4, 5, 6, 7])] {
        let rep = audit_one(ConcreteTarget::CustomSBox(CustomSBoxTarget {
            label: Some(name.to_string()),
            name: name.to_string(),
            table,
            rounds: None,
            branch_number: None,
        }));
        assert_eq!(rep.targets[0].verdict(), OvenVerdict::BurntWeak);
        assert!(rep.targets[0]
            .diagnostics
            .iter()
            .any(|d| d.message.contains("weak linear bias")));
    }

    // AES S-box remains clean (0 FP).
    let aes_rep = audit_one(ConcreteTarget::CustomSBox(CustomSBoxTarget {
        label: Some("aes".to_string()),
        name: "AES".to_string(),
        table: proofoven_cryptanalysis::symmetric_trails::AES_SBOX.to_vec(),
        rounds: None,
        branch_number: None,
    }));
    assert_eq!(aes_rep.targets[0].verdict(), OvenVerdict::Baked);
    assert!(aes_rep.diagnostics.is_empty());

    // Serde accepts both custom_sbox and custom_s_box.
    let j1 = r#"{"kind":"custom_sbox","name":"s1","table":[0,1,2,3]}"#;
    let j2 = r#"{"kind":"custom_s_box","name":"s2","table":[0,1,2,3]}"#;
    assert_eq!(parse_targets_json(j1).unwrap()[0].kind_name(), "custom_sbox");
    assert_eq!(parse_targets_json(j2).unwrap()[0].kind_name(), "custom_sbox");

    // Huge p_bits must return fast without hang/OOM.
    let start = Instant::now();
    let mut huge = RsaKeyTarget::public(bi("143"), bi("3"));
    huge.partial_p_msb = Some(PartialPrimeHint {
        bits: 1,
        value: bi("1"),
        p_bits: Some(1_000_000),
    });
    huge.partial_dp_msb = Some(PartialPrimeHint {
        bits: 1,
        value: bi("1"),
        p_bits: Some(1_000_000),
    });
    let _ = audit_one(ConcreteTarget::RsaKey(huge));
    assert!(start.elapsed().as_secs() < 2);

    // Common modulus where gcd(c1, n) > 1 emits BRK-RSA-GCD.
    let p = bi("1000003");
    let q = bi("1000033");
    let n = &p * &q;
    let m = bi("7") * &p;
    let e1 = bi("17");
    let e2 = bi("65537");
    let rep_cm = audit_one(ConcreteTarget::RsaCommonModulus(RsaCommonModulusTarget {
        label: Some("cm_gcd".to_string()),
        n: n.clone(),
        c1: m.modpow(&e1, &n),
        e1,
        c2: m.modpow(&e2, &n),
        e2,
    }));
    assert!(rep_cm.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-GCD"));

    // Standard common modulus (gcd(c, n) == 1) still emits BRK-RSA-COMMON-MODULUS.
    let m2 = bi("424242");
    let rep_cm2 = audit_one(ConcreteTarget::RsaCommonModulus(RsaCommonModulusTarget {
        label: Some("cm_std".to_string()),
        n: n.clone(),
        c1: m2.modpow(&bi("17"), &n),
        e1: bi("17"),
        c2: m2.modpow(&bi("65537"), &n),
        e2: bi("65537"),
    }));
    assert!(rep_cm2.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-COMMON-MODULUS"));
}

// ---------------------------------------------------------------------------
// R4-CA-01 & R4-CA-08: targeted_keys.rs safety, RFC 8017 v1, multi-PEM, preamble
// ---------------------------------------------------------------------------

#[test]
fn r4_ca_01_and_08_key_parsing_guards_multiprime_and_multiblock_pem() {
    // R4-CA-01: OpenSSH private key with p = 1, q = n must Err, never panic.
    let bad_ssh = make_openssh_private_pem(&bi("15"), &bi("3"), &bi("1"), &bi("1"), &bi("1"), &bi("15"), None);
    assert!(parse_rsa_key_text(&bad_ssh).is_err());

    // Negative mpint in OpenSSH private key must Err.
    let neg_ssh = make_openssh_private_pem(&bi("15"), &bi("3"), &bi("1"), &bi("2"), &bi("3"), &bi("5"), Some(&[0xff]));
    assert!(parse_rsa_key_text(&neg_ssh).is_err());

    // Valid OpenSSH private key parses cleanly.
    let ok_ssh = make_openssh_private_pem(&bi("15"), &bi("3"), &bi("3"), &bi("2"), &bi("3"), &bi("5"), None);
    let parsed_ok = parse_rsa_key_text(&ok_ssh).expect("valid ssh private key");
    assert_eq!(parsed_ok.n, bi("15"));

    // R4-CA-08: RFC 8017 version=1 3-prime RSA key parses otherPrimeInfos cleanly.
    let p = bi("10007");
    let q = bi("10009");
    let r = bi("10037");
    let n = &p * &q * &r;
    let e = bi("65537");
    let lcm = lcm_big(&lcm_big(&(&p - 1), &(&q - 1)), &(&r - 1));
    let d = mod_inv(&e, &lcm).unwrap();
    let dp = mod_norm(&d, &(&p - 1));
    let dq = mod_norm(&d, &(&q - 1));
    let dr = mod_norm(&d, &(&r - 1));
    let qinv = mod_inv(&q, &p).unwrap();
    let t_r = mod_inv(&(&p * &q), &r).unwrap();
    let mp_der = der_seq(&[
        der_int(&bi("1")),
        der_int(&n),
        der_int(&e),
        der_int(&d),
        der_int(&p),
        der_int(&q),
        der_int(&dp),
        der_int(&dq),
        der_int(&qinv),
        der_seq(&[der_seq(&[der_int(&r), der_int(&dr), der_int(&t_r)])]),
    ]);
    let mp_pem = format!(
        "Bag Attributes\n    friendlyName: multiprime\n-----BEGIN RSA PRIVATE KEY-----\n{}\n-----END RSA PRIVATE KEY-----\n",
        b64_encode(&mp_der)
    );
    let mp_key = parse_rsa_key_text(&mp_pem).expect("RFC 8017 v1 + preamble parses");
    assert_eq!(mp_key.primes.len(), 3);
    let mp_rep = audit_one(ConcreteTarget::RsaKey(mp_key));
    assert!(!mp_rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));

    // Degenerate PKCS#1 private key (n = 0, e = 0) rejected.
    let degen_der = der_seq(&[
        der_int(&bi("0")),
        der_int(&bi("0")),
        der_int(&bi("0")),
        der_int(&bi("0")),
        der_int(&bi("0")),
        der_int(&bi("0")),
        der_int(&bi("0")),
        der_int(&bi("0")),
        der_int(&bi("0")),
    ]);
    let degen_pem = format!(
        "-----BEGIN RSA PRIVATE KEY-----\n{}\n-----END RSA PRIVATE KEY-----\n",
        b64_encode(&degen_der)
    );
    assert!(parse_rsa_key_text(&degen_pem).is_err());

    // Multi-block PEM: healthy 2049-bit key followed by broken n=15, e=3 -> BOTH returned!
    let n_healthy = (BigInt::one() << 2048usize) + bi("12345");
    let pub_healthy = der_seq(&[der_int(&n_healthy), der_int(&bi("65537"))]);
    let pub_broken = der_seq(&[der_int(&bi("15")), der_int(&bi("3"))]);
    let bundle = format!(
        "-----BEGIN RSA PUBLIC KEY-----\n{}\n-----END RSA PUBLIC KEY-----\n-----BEGIN RSA PUBLIC KEY-----\n{}\n-----END RSA PUBLIC KEY-----\n",
        b64_encode(&pub_healthy),
        b64_encode(&pub_broken),
    );
    let all = parse_rsa_keys_text(&bundle).expect("multi-block PEM");
    assert_eq!(all.len(), 2);
    let bundle_path = temp_file("bundle.pem", bundle.as_bytes());
    let doc = load_rsa_key_file(&bundle_path, &BTreeMap::new()).expect("load bundle");
    assert_eq!(doc.targets.len(), 2);
    let mut budget = AttackBudget::default();
    let rep_b = audit_targets(&doc.targets, &AuditPolicy::default(), &mut budget);
    assert!(rep_b.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-GCD"));

    // Encrypted RFC 1421 header gives explicit encrypted-key error.
    let enc_pem = "-----BEGIN RSA PRIVATE KEY-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00\n\nAAAA\n-----END RSA PRIVATE KEY-----\n";
    let err = parse_rsa_key_text(enc_pem).unwrap_err();
    assert!(err.contains("encrypted"), "unexpected error: {err}");
}

// ---------------------------------------------------------------------------
// R4-CA-02, R4-CA-03, R4-CA-04, R4-CA-07: targeted_oven.rs extraction
// ---------------------------------------------------------------------------

#[test]
fn r4_ca_02_03_04_07_trace_and_oven_extraction() {
    // R4-CA-02: leaked_lsb_bits param must NOT trigger MSB auto-guess, and
    // public event before leak event must keep leaked_value.
    let q_p256 = proofoven_eval::stdlib::crypto::ec_order_for_curve("P256");
    let d = bi("0x23b8c1e9392457de3eb13b9046685257bdd640fb06671ad11c80317fa3b1799d");
    let mut lines = String::new();
    let mut seed = 0x9e3779b97f4a7c15u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed
    };
    for step in 0..40usize {
        let r = BigInt::from(next()) % &q_p256;
        let z = BigInt::from(next()) % &q_p256;
        let k_low = BigInt::from(next() & 0xff);
        let k_hi = BigInt::from(next()) << 8usize;
        let k = &k_hi | &k_low;
        let s = mod_norm(&(mod_inv(&k, &q_p256).unwrap() * (&z + &r * &d)), &q_p256);
        lines.push_str(&format!(
            "{{\"step\":{},\"round\":1,\"party\":\"P\",\"kind\":\"send\",\"detail\":\"p256 {{r: 0x{:x}, s: 0x{:x}, z: 0x{:x}}}\"}}\n",
            step * 2, r, s, z
        ));
        lines.push_str(&format!(
            "{{\"step\":{},\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"leak {{r: 0x{:x}, s: 0x{:x}, z: 0x{:x}, leak: 0x{:x}}}\"}}\n",
            step * 2 + 1, r, s, z, k_low
        ));
    }
    let (_, events, views) = parse_trace_jsonl(&lines).expect("parse lsb trace");
    let mut params = BTreeMap::new();
    params.insert("leaked_lsb_bits".to_string(), "8".to_string());
    let targets = targets_from_views_and_trace(&views, &events, &params).expect("extract lsb");
    let ConcreteTarget::EcdsaHnp(ref hnp) = targets[0] else {
        panic!("expected ecdsa_hnp");
    };
    assert_eq!(hnp.leaked_msb_bits, None);
    assert_eq!(hnp.leaked_lsb_bits, Some(8));
    assert!(hnp.samples.iter().all(|s| s.leaked_value.is_some()));

    // R4-CA-03: secp256k1 trace honors explicit curve_order_q and recovers exact sk.
    let q_k1 = bi("0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
    let d_k1 = bi("0xdeadbeefcafebabe1234567890abcdef1234567890abcdef1234567890abcdef");
    let k_k1 = bi("0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00");
    let (rx, _) = secp256k1_mul_g(&k_k1);
    let r_k1 = mod_norm(&rx, &q_k1);
    let z1 = bi("0xaaaa");
    let z2 = bi("0xbbbb");
    let s1 = mod_norm(&(mod_inv(&k_k1, &q_k1).unwrap() * (&z1 + &r_k1 * &d_k1)), &q_k1);
    let s2 = mod_norm(&(mod_inv(&k_k1, &q_k1).unwrap() * (&z2 + &r_k1 * &d_k1)), &q_k1);
    let k1_trace = format!(
        "{{\"step\":0,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"secp256k1 {{curve_order_q: 0x{:x}, r: 0x{:x}, s: 0x{:x}, z: 0x{:x}}}\"}}\n{{\"step\":1,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"secp256k1 {{curve_order_q: 0x{:x}, r: 0x{:x}, s: 0x{:x}, z: 0x{:x}}}\"}}\n",
        q_k1, r_k1, s1, z1, q_k1, r_k1, s2, z2
    );
    let (_, k1_ev, k1_views) = parse_trace_jsonl(&k1_trace).unwrap();
    let k1_targets = targets_from_views_and_trace(&k1_views, &k1_ev, &BTreeMap::new()).unwrap();
    let rep_k1 = audit_one(k1_targets[0].clone());
    let wk1 = rep_k1.witnesses.iter().find(|w| w.attack_id == "BRK-ECDSA-HNP").expect("secp256k1 reuse");
    assert_eq!(wk1.recovered_secret.as_deref(), Some(format!("sk=0x{:x}", d_k1).as_str()));

    // Unknown curve trace with no curve_order_q returns Err instead of assuming P-256.
    let unk_trace = "{\"step\":0,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"sig {r: 5, s: 7, z: 9}\"}\n";
    let (_, unk_ev, unk_views) = parse_trace_jsonl(unk_trace).unwrap();
    assert!(targets_from_views_and_trace(&unk_views, &unk_ev, &BTreeMap::new()).is_err());

    // R4-CA-04: inferred .oven RSA map keeps Bellcore fields, inferred moduli works, sbox not shadowed.
    let p_bc = next_prime(&((BigInt::one() << 127usize) + bi("77")));
    let q_bc = next_prime(&((BigInt::one() << 127usize) + bi("99999")));
    let n_bc = &p_bc * &q_bc;
    let e_bc = bi("65537");
    let d_bc = mod_inv(&e_bc, &lcm_big(&(&p_bc - 1), &(&q_bc - 1))).unwrap();
    let m_bc = bi("0xdeadbeefcafebabe");
    let m1 = m_bc.modpow(&d_bc, &p_bc);
    let m2 = (&m_bc.modpow(&d_bc, &q_bc) + BigInt::one()) % &q_bc;
    let qinv_bc = mod_inv(&q_bc, &p_bc).unwrap();
    let sf_bc = &m2 + mod_norm(&((&m1 - &m2) * &qinv_bc), &p_bc) * &q_bc;
    let oven_src = format!(
        "level L1\nconst bellcore = {{ n: \"0x{:x}\", e: 65537, faulty_signature: \"0x{:x}\", message: \"0x{:x}\" }}\nconst mods = {{ moduli: [\"0x{:x}\", \"0x{:x}\"] }}\nsbox LinearBox(x: Byte) -> Byte = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]\n",
        n_bc, sf_bc, m_bc, bi("1000003") * bi("1000033"), bi("1000003") * bi("1000037")
    );
    let ast = parse_file(&oven_src).expect("parse oven");
    let ext = extract_targets_from_oven(&ast, EvalOptions::default(), None, &BTreeMap::new())
        .expect("extract oven");
    assert!(ext.targets.iter().any(|t| matches!(t, ConcreteTarget::RsaKey(k) if k.faulty_signature.is_some())));
    assert!(ext.targets.iter().any(|t| matches!(t, ConcreteTarget::RsaModuli(_))));
    assert!(ext.targets.iter().any(|t| matches!(t, ConcreteTarget::CustomSBox(s) if s.name == "LinearBox")));
    let mut budget = AttackBudget::default();
    let rep_oven = audit_targets(&ext.targets, &AuditPolicy::default(), &mut budget);
    assert!(rep_oven.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-BELLCORE"));
    assert!(rep_oven.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-GCD"));
    assert!(rep_oven.diagnostics.iter().any(|d| d.code == "W_SYM_WEAK_SBOX"));

    // R4-CA-07: generic const N / e must NOT be extracted as RSA key.
    let ne_src = "level L1\nconst N = 15\nconst e = 3\n";
    let ne_ast = parse_file(ne_src).expect("parse ne oven");
    let ne_ext = extract_targets_from_oven(&ne_ast, EvalOptions::default(), None, &BTreeMap::new())
        .expect("extract ne oven");
    assert!(ne_ext.targets.is_empty(), "generic N/e must not trigger RSA extraction: {:?}", ne_ext.targets);

    // R4-CA-07: `=`-separated nested map with `:` inside preserves partial_p_msb.
    let p_nest = bi("0x40000000000000000000000000000007");
    let q_nest = bi("0xc00000000000000000000000000003043");
    let n_nest = &p_nest * &q_nest;
    let nest_trace = format!(
        "{{\"step\":0,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"rsa {{n = 0x{:x}, e = 65537, partial_p_msb = {{bits: 80, value: 0x80000000000000000000, p_bits: 127}}}}\"}}\n",
        n_nest
    );
    let (_, nest_ev, nest_views) = parse_trace_jsonl(&nest_trace).unwrap();
    let nest_targets = targets_from_views_and_trace(&nest_views, &nest_ev, &BTreeMap::new()).unwrap();
    let rep_nest = audit_one(nest_targets[0].clone());
    assert!(rep_nest.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-COPPERSMITH"));
}

// ---------------------------------------------------------------------------
// R2-SLV-04: ROCA fingerprint works at 512 & 1024 bits (including a = 550k)
// ---------------------------------------------------------------------------

#[test]
fn r2_slv_04_roca_512_and_1024_bits_and_clean_controls() {
    let primes_15 = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    let m15: BigInt = primes_15.iter().map(|&p| BigInt::from(p)).product();
    let roca_res = bi("65537").modpow(&bi("550000"), &m15);
    let mut bad_res = bi("5");
    while !bad_res.gcd(&m15).is_one() || proofoven_lattice::roca_fingerprint(&bad_res) {
        bad_res += BigInt::from(2u32);
    }

    for bits in [512usize, 1024usize] {
        let base = BigInt::one() << (bits - 1);
        let k_roca = (&base - &roca_res) / &m15 + BigInt::one();
        let n_roca = &k_roca * &m15 + &roca_res;
        assert_eq!(n_roca.bits() as usize, bits);
        let rep = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(n_roca, bi("65537"))));
        assert!(
            rep.diagnostics.iter().any(|d| d.code == "W_KEY_ROCA_FINGERPRINT"),
            "expected ROCA warning at {bits} bits (a=550000)"
        );

        let k_clean = (&base - &bad_res) / &m15 + BigInt::one();
        let n_clean = &k_clean * &m15 + &bad_res;
        let rep_c = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(n_clean, bi("65537"))));
        assert!(
            !rep_c.diagnostics.iter().any(|d| d.code == "W_KEY_ROCA_FINGERPRINT"),
            "unexpected ROCA FP at {bits} bits"
        );
    }
}

// ---------------------------------------------------------------------------
// R2-SLV-01: Boneh-Durfee 0.25 < delta < 0.27 & safe RSA runtime/0-FP
// ---------------------------------------------------------------------------

#[test]
fn r2_slv_01_boneh_durfee_above_wiener_and_safe_rsa_fast() {
    // 256-bit RSA modulus with distant primes (immune to Fermat) and d ≈ N^0.262 (outside Wiener's 0.25 bound).
    let p = next_prime(&((BigInt::one() << 127usize) + bi("0x123456789abcdef0123456789abc")));
    let q = next_prime(&((BigInt::one() << 127usize) + bi("0x6789abcdef0123456789abcdef01")));
    let n = &p * &q;
    let phi = (&p - BigInt::one()) * (&q - BigInt::one());
    let mut d = (BigInt::one() << 66usize) + bi("1337");
    while !d.gcd(&phi).is_one() {
        d += BigInt::from(2u32);
    }
    let e = mod_inv(&d, &phi).unwrap();
    let delta = (d.bits() as f64) / (n.bits() as f64);
    assert!(delta > 0.25 && delta < 0.27, "delta={delta}");

    let t_bd0 = Instant::now();
    let rep = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(n.clone(), e)));
    eprintln!("bd delta={delta:.4}: {:?} witnesses={:?}", t_bd0.elapsed(), rep.witnesses.iter().map(|w| &w.attack_id).collect::<Vec<_>>());
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-BONEH-DURFEE"),
        "expected BRK-RSA-BONEH-DURFEE for delta={delta:.4}; checks={:?}",
        rep.targets[0].checks
    );

    // Safe 2048-bit RSA key with e = 65537 stays fast and clean (0 FP).
    let safe_n = (BigInt::one() << 2047usize) + bi("12345");
    let start = Instant::now();
    let rep_safe = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(safe_n, bi("65537"))));
    let elapsed = start.elapsed();
    eprintln!("safe 2048 e=65537: {:?}", elapsed);
    assert!(rep_safe.witnesses.is_empty());
    assert!(elapsed.as_secs_f64() < 2.0, "safe 2048-bit RSA took {elapsed:?}");

    // Safe 256-bit RSA key with random large e (d ~ 255 bits) has 0 FP.
    // Test (0.265, 5, 2) directly (previously measured: (0.265,5,2)=4.7s, (0.27,6,2)=21.3s, (0.275,7,3)>34s).
    let e_safe = next_prime(&((BigInt::one() << 250usize) + bi("77777")));
    let t_i = Instant::now();
    let mut ops = 10_000_000u64;
    let res = proofoven_lattice::boneh_durfee_factor(&n, &e_safe, 0.265, 5, 2, &mut ops);
    eprintln!("safe 256 bd (0.265, 5, 2): {:?} found={}", t_i.elapsed(), res.is_some());
    assert!(res.is_none());
}

// ---------------------------------------------------------------------------
// R2-SLV-03: LWE noiseless & uniform-secret q-ary image BDD + 0-FP control
// ---------------------------------------------------------------------------

#[test]
fn r2_slv_03_lwe_noiseless_uniform_secret_and_negative() {
    // 1) 4-dim noiseless (e = 0) uniform-secret LWE mod 65537.
    let q = bi("65537");
    let s_true = vec![bi("12345"), bi("23456"), bi("34567"), bi("45678")];
    let a: Vec<Vec<BigInt>> = vec![
        vec![bi("3"), bi("17"), bi("25"), bi("41")],
        vec![bi("11"), bi("5"), bi("31"), bi("7")],
        vec![bi("19"), bi("29"), bi("2"), bi("13")],
        vec![bi("23"), bi("37"), bi("43"), bi("53")],
        vec![bi("61"), bi("47"), bi("59"), bi("71")],
        vec![bi("73"), bi("79"), bi("83"), bi("89")],
        vec![bi("97"), bi("101"), bi("103"), bi("107")],
        vec![bi("109"), bi("113"), bi("127"), bi("131")],
    ];
    let b: Vec<BigInt> = a
        .iter()
        .map(|row| {
            let acc: BigInt = row.iter().zip(&s_true).map(|(x, y)| x * y).sum();
            mod_norm(&acc, &q)
        })
        .collect();
    let rep = audit_one(ConcreteTarget::SmallLwe(SmallLweTarget {
        label: Some("noiseless_uniform".to_string()),
        a: a.clone(),
        b: b.clone(),
        q: q.clone(),
        error_bound: Some(bi("0")),
        secret_bound: None,
        block_size: None,
    }));
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-LWE-LATTICE" && w.reexecuted_verified),
        "noiseless uniform LWE must be recovered: {:?}",
        rep.targets[0].checks
    );

    // 2) Small-noise uniform-secret LWE (secret_bound = None, error_bound = 1).
    let q2 = bi("101");
    let s2 = vec![bi("40"), bi("66"), bi("29"), bi("48")]; // large mod 101
    let e2 = [bi("1"), bi("-1"), bi("0"), bi("1"), bi("-1"), bi("0"), bi("1"), bi("0")];
    let b2: Vec<BigInt> = a
        .iter()
        .zip(&e2)
        .map(|(row, err)| {
            let acc: BigInt = row.iter().zip(&s2).map(|(x, y)| x * y).sum();
            mod_norm(&(acc + err), &q2)
        })
        .collect();
    let rep2 = audit_one(ConcreteTarget::SmallLwe(SmallLweTarget {
        label: Some("noisy_uniform".to_string()),
        a: a.clone(),
        b: b2,
        q: q2.clone(),
        error_bound: Some(bi("1")),
        secret_bound: None,
        block_size: Some(12),
    }));
    assert!(
        rep2.witnesses.iter().any(|w| w.attack_id == "BRK-LWE-LATTICE" && w.reexecuted_verified),
        "small-noise uniform LWE must be recovered: {:?}",
        rep2.targets[0].checks
    );

    // 3) Negative (0 FP): inconsistent vector b with error_bound = 0 returns 0 witnesses.
    let mut b_bad = b;
    b_bad[0] = mod_norm(&(&b_bad[0] + bi("1")), &q);
    let rep_neg = audit_one(ConcreteTarget::SmallLwe(SmallLweTarget {
        label: Some("inconsistent".to_string()),
        a,
        b: b_bad,
        q,
        error_bound: Some(bi("0")),
        secret_bound: None,
        block_size: None,
    }));
    assert!(rep_neg.witnesses.is_empty());
}

// ===========================================================================
// Wave W4 Red-Team regression tests (Bugs #7, #8, #12, #13, #17)
// ===========================================================================

#[test]
fn w4_rt_bug07_safe_256_and_512_large_e_rsa_fast_and_vulnerable_recovers() {
    // Safe 256-bit and 512-bit large-e RSA keys (distant primes, immune to Fermat)
    // must terminate cleanly in < 5s (0 FP).
    let p256 = next_prime(&((BigInt::one() << 127usize) + bi("0x1111222233334444555566667777888")));
    let q256 = next_prime(&((BigInt::one() << 127usize) + bi("0x6999888877776666555544443333222")));
    let n256 = &p256 * &q256;
    let e256_safe = next_prime(&((BigInt::one() << 250usize) + bi("99991")));
    let t256 = Instant::now();
    let rep256 = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(n256, e256_safe)));
    let el256 = t256.elapsed();
    eprintln!("w4_rt_bug07 safe 256b large-e: {el256:?}");
    assert!(rep256.witnesses.is_empty());
    assert!(el256.as_secs_f64() < 5.0, "safe 256-bit large-e RSA took {el256:?}");

    let p512 = next_prime(&((BigInt::one() << 255usize) + bi("0x123456789abcdef0123456789abcdef0123456789abcdef0")));
    let q512 = next_prime(&((BigInt::one() << 255usize) + bi("0x6789abcdef0123456789abcdef0123456789abcdef012345")));
    let n512 = &p512 * &q512;
    let e512_safe = next_prime(&((BigInt::one() << 506usize) + bi("123457")));
    let t512 = Instant::now();
    let rep512 = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(n512, e512_safe)));
    let el512 = t512.elapsed();
    eprintln!("w4_rt_bug07 safe 512b large-e: {el512:?}");
    assert!(rep512.witnesses.is_empty());
    assert!(el512.as_secs_f64() < 5.0, "safe 512-bit large-e RSA took {el512:?}");

    // Vulnerable 256-bit key with delta ≈ 0.2627 still recovers BRK-RSA-BONEH-DURFEE.
    let p_v = next_prime(&((BigInt::one() << 127usize) + bi("0x123456789abcdef0123456789abc")));
    let q_v = next_prime(&((BigInt::one() << 127usize) + bi("0x6789abcdef0123456789abcdef01")));
    let n_v = &p_v * &q_v;
    let phi_v = (&p_v - BigInt::one()) * (&q_v - BigInt::one());
    let mut d_v = (BigInt::one() << 66usize) + bi("1337");
    while !d_v.gcd(&phi_v).is_one() {
        d_v += BigInt::from(2u32);
    }
    let e_v = mod_inv(&d_v, &phi_v).unwrap();
    let tv = Instant::now();
    let rep_v = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(n_v, e_v)));
    eprintln!("w4_rt_bug07 vuln 256b: {:?}", tv.elapsed());
    assert!(rep_v.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-BONEH-DURFEE"));
}

#[test]
fn w4_rt_bug08_hastad_3x256_unplanted_fast_and_planted_recovers() {
    let p1 = next_prime(&((BigInt::one() << 127usize) + bi("101")));
    let q1 = next_prime(&((BigInt::one() << 127usize) + bi("1000003")));
    let p2 = next_prime(&((BigInt::one() << 127usize) + bi("2000003")));
    let q2 = next_prime(&((BigInt::one() << 127usize) + bi("3000017")));
    let p3 = next_prime(&((BigInt::one() << 127usize) + bi("4000037")));
    let q3 = next_prime(&((BigInt::one() << 127usize) + bi("5000011")));
    let n1 = &p1 * &q1;
    let n2 = &p2 * &q2;
    let n3 = &p3 * &q3;

    // Unplanted 3x256-bit linearly padded Håstad must finish cleanly in < 5s (0 FP).
    let unplanted = vec![
        RsaCongruence {
            c: bi("0x1234567890abcdef1234567890abcdef"),
            n: n1.clone(),
            a: Some(bi("3")),
            b: Some(bi("17")),
        },
        RsaCongruence {
            c: bi("0x234567890abcdef1234567890abcdef1"),
            n: n2.clone(),
            a: Some(bi("5")),
            b: Some(bi("29")),
        },
        RsaCongruence {
            c: bi("0x34567890abcdef1234567890abcdef12"),
            n: n3.clone(),
            a: Some(bi("7")),
            b: Some(bi("43")),
        },
    ];
    let t_u = Instant::now();
    let rep_u = audit_one(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("hastad_unplanted_3x256".to_string()),
        e: 3,
        pairs: unplanted,
    }));
    let el_u = t_u.elapsed();
    eprintln!("w4_rt_bug08 unplanted 3x256: {el_u:?}");
    assert!(!rep_u.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-HASTAD"));
    assert!(el_u.as_secs_f64() < 5.0, "unplanted 3x256 hastad took {el_u:?}");

    // Planted 3x256-bit linear-padded Håstad still recovers BRK-RSA-HASTAD.
    let m = bi("0x0123456789abcdef0123456789abcdef");
    let planted: Vec<RsaCongruence> = [
        (bi("3"), bi("17"), n1),
        (bi("5"), bi("29"), n2),
        (bi("7"), bi("43"), n3),
    ]
    .into_iter()
    .map(|(a, b, n)| RsaCongruence {
        c: mod_norm(&(&a * &m + &b), &n).modpow(&BigInt::from(3u32), &n),
        n,
        a: Some(a),
        b: Some(b),
    })
    .collect();
    let t_p = Instant::now();
    let rep_p = audit_one(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("hastad_planted_3x256".to_string()),
        e: 3,
        pairs: planted,
    }));
    eprintln!("w4_rt_bug08 planted 3x256: {:?}", t_p.elapsed());
    let wp = rep_p
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-RSA-HASTAD")
        .expect("planted 3x256 hastad must recover");
    assert_eq!(wp.recovered_secret.as_deref(), Some(format!("m=0x{:x}", m).as_str()));
}

#[test]
fn w4_rt_bug12_multiprime_rsa_validates_dp_dq_qinv() {
    let p = next_prime(&((BigInt::one() << 63usize) + bi("101")));
    let q = next_prime(&((BigInt::one() << 63usize) + bi("1000003")));
    let r = next_prime(&((BigInt::one() << 63usize) + bi("2000003")));
    let n = &p * &q * &r;
    let e = bi("65537");
    let lcm = lcm_big(&lcm_big(&(&p - 1), &(&q - 1)), &(&r - 1));
    let d = mod_inv(&e, &lcm).unwrap();
    let dp = mod_norm(&d, &(&p - 1));
    let dq = mod_norm(&d, &(&q - 1));
    let qinv = mod_inv(&q, &p).unwrap();

    let base_key = |dp_v, dq_v, qinv_v, label: &str| {
        let mut t = RsaKeyTarget::public(n.clone(), e.clone());
        t.label = Some(label.to_string());
        t.d = Some(d.clone());
        t.primes = vec![p.clone(), q.clone(), r.clone()];
        t.dp = dp_v;
        t.dq = dq_v;
        t.qinv = qinv_v;
        ConcreteTarget::RsaKey(t)
    };

    // Valid 3-prime CRT exponents pass cleanly (0 BRK-RSA-CRT).
    let rep_ok = audit_one(base_key(Some(dp.clone()), Some(dq.clone()), Some(qinv.clone()), "mp_valid"));
    assert!(
        !rep_ok.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"),
        "valid 3-prime CRT must pass: {:?}",
        rep_ok.targets[0].checks
    );

    // Bogus dp, dq, qinv with valid d MUST emit BRK-RSA-CRT.
    let rep_bogus_all = audit_one(base_key(Some(bi("12345")), Some(bi("54321")), Some(bi("999")), "mp_bogus_all"));
    assert!(rep_bogus_all.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));

    // Individual mismatches also emit BRK-RSA-CRT.
    let rep_dp = audit_one(base_key(Some(bi("12345")), Some(dq.clone()), Some(qinv.clone()), "mp_bad_dp"));
    assert!(rep_dp.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));
    let rep_dq = audit_one(base_key(Some(dp.clone()), Some(bi("54321")), Some(qinv.clone()), "mp_bad_dq"));
    assert!(rep_dq.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));
    let rep_qi = audit_one(base_key(Some(dp), Some(dq), Some(bi("999")), "mp_bad_qinv"));
    assert!(rep_qi.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));
}

#[test]
fn w4_rt_bug13_ecdsa_nonce_reuse_survives_unrelated_malformed_sample() {
    let q = bi("0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
    let d_true = bi("0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef1");
    let k = bi("0xabcdef0123456789abcdef0123456789abcdef0123456789abcdef012345678");
    let (rx, _) = secp256k1_mul_g(&k);
    let r = mod_norm(&rx, &q);
    let z1 = bi("0x1111111111111111111111111111111111111111111111111111111111111111");
    let z2 = bi("0x2222222222222222222222222222222222222222222222222222222222222222");
    let k_inv = mod_inv(&k, &q).unwrap();
    let half_q = &q >> 1usize;
    let s1_raw = mod_norm(&(&k_inv * (&z1 + &r * &d_true)), &q);
    let s2_raw = mod_norm(&(&k_inv * (&z2 + &r * &d_true)), &q);
    // Force opposite low-S parities (one negated: s -> q - s) to exercise BIP-62 low-S reuse too.
    let s1 = if s1_raw > half_q { &q - &s1_raw } else { s1_raw };
    let s2 = if s2_raw <= half_q { &q - &s2_raw } else { s2_raw };
    let (pkx, pky) = secp256k1_mul_g(&d_true);
    let pk_obj = EcdsaPublicKey {
        curve: "secp256k1".to_string(),
        x: Some(pkx),
        y: Some(pky),
        exp: None,
        inf: false,
    };

    let samples = vec![
        EcdsaSample { r: r.clone(), s: s1, z: z1, leaked_value: None },
        EcdsaSample { r: r.clone(), s: s2, z: z2, leaked_value: None },
        // Unrelated malformed samples (s = 0, r = 0, s >= q) must not abort recovery!
        EcdsaSample { r: bi("0x999"), s: BigInt::zero(), z: bi("0x555"), leaked_value: None },
        EcdsaSample { r: BigInt::zero(), s: bi("0x777"), z: bi("0x333"), leaked_value: None },
        EcdsaSample { r: bi("0x888"), s: &q + BigInt::one(), z: bi("0x444"), leaked_value: None },
    ];

    for (label, pk) in [("with_pk", Some(pk_obj)), ("no_pk", None)] {
        let rep = audit_one(ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
            label: Some(format!("secp256k1_malformed_{label}")),
            curve_order_q: q.clone(),
            samples: samples.clone(),
            leaked_msb_bits: None,
            leaked_lsb_bits: None,
            public_key: pk,
            bkz_block_size: None,
        }));
        let w = rep
            .witnesses
            .iter()
            .find(|w| w.attack_id == "BRK-ECDSA-HNP")
            .unwrap_or_else(|| panic!("expected recovery for {label}: {:?}", rep.targets[0].checks));
        assert_eq!(w.recovered_secret.as_deref(), Some(format!("sk=0x{:x}", d_true).as_str()));
        assert!(
            rep.diagnostics.iter().any(|d| d.code == "W_KEY_EC_INVALID"),
            "expected warning diagnostic when malformed samples are skipped"
        );
    }

    // Negative (0 FP): only malformed samples sharing r must recover nothing.
    let rep_bad = audit_one(ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("only_malformed".to_string()),
        curve_order_q: q,
        samples: vec![
            EcdsaSample { r: r.clone(), s: BigInt::zero(), z: bi("0x1"), leaked_value: None },
            EcdsaSample { r, s: BigInt::zero(), z: bi("0x2"), leaked_value: None },
        ],
        leaked_msb_bits: None,
        leaked_lsb_bits: None,
        public_key: None,
        bkz_block_size: None,
    }));
    assert!(rep_bad.witnesses.is_empty());
}

#[test]
fn w4_rt_bug17_schnorr_negated_nonce_reuse_and_zero_fp() {
    let q = bi("0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
    let d_true = bi("0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
    let k = bi("0x0fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321");
    let (rx, _) = secp256k1_mul_g(&k);
    let r_pt = mod_norm(&rx, &q);
    let (pkx, pky) = secp256k1_mul_g(&d_true);
    let pk_obj = EcdsaPublicKey {
        curve: "secp256k1".to_string(),
        x: Some(pkx),
        y: Some(pky),
        exp: None,
        inf: false,
    };
    let z1 = bi("0x1111111111111111111111111111111111111111111111111111111111111111");
    let z2 = bi("0x3333333333333333333333333333333333333333333333333333333333333333");
    let expected = format!("sk=0x{:x}", d_true);

    // Case 1: s1 = k + z1*d, s2 = -k + z2*d (BIP-340 even-Y nonce negation)
    let s1_pos = mod_norm(&(&k + &z1 * &d_true), &q);
    let s2_pos = mod_norm(&(-&k + &z2 * &d_true), &q);
    // Case 2: s1 = k - z1*d, s2 = -k - z2*d
    let s1_neg = mod_norm(&(&k - &z1 * &d_true), &q);
    let s2_neg = mod_norm(&(-&k - &z2 * &d_true), &q);

    for (label, s1, s2, pk) in [
        ("pos_with_pk", s1_pos.clone(), s2_pos.clone(), Some(pk_obj.clone())),
        ("pos_curve_no_pk", s1_pos.clone(), s2_pos.clone(), None),
        ("neg_with_pk", s1_neg, s2_neg, Some(pk_obj.clone())),
    ] {
        let rep = audit_one(ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
            label: Some(format!("schnorr_neg_nonce_{label}")),
            curve_order_q: q.clone(),
            samples: vec![
                EcdsaSample { r: r_pt.clone(), s: s1, z: z1.clone(), leaked_value: None },
                EcdsaSample { r: r_pt.clone(), s: s2, z: z2.clone(), leaked_value: None },
            ],
            leaked_msb_bits: None,
            leaked_lsb_bits: None,
            public_key: pk,
            bkz_block_size: None,
        }));
        let w = rep
            .witnesses
            .iter()
            .find(|w| w.attack_id == "BRK-ECDSA-HNP")
            .unwrap_or_else(|| panic!("expected recovery for {label}: {:?}", rep.targets[0].checks));
        assert_eq!(w.recovered_secret.as_deref(), Some(expected.as_str()));
    }

    // Negative 1 (0 FP): arbitrary hash r without public_key must NOT fabricate a secret.
    let r_hash = bi("0x7777777777777777777777777777777777777777777777777777777777777777");
    let rep_no_pk = audit_one(ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("schnorr_neg_no_pk_hash_r".to_string()),
        curve_order_q: q.clone(),
        samples: vec![
            EcdsaSample { r: r_hash.clone(), s: s1_pos, z: z1.clone(), leaked_value: None },
            EcdsaSample { r: r_hash, s: s2_pos, z: z2.clone(), leaked_value: None },
        ],
        leaked_msb_bits: None,
        leaked_lsb_bits: None,
        public_key: None,
        bkz_block_size: None,
    }));
    assert!(rep_no_pk.witnesses.is_empty());

    // Negative 2 (0 FP): distinct nonces even with same r and public_key must NOT falsely recover.
    let k2 = bi("0x55556666777788889999aaaabbbbccccddddeeeeffff00001111222233334444");
    let rep_distinct = audit_one(ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("schnorr_distinct_nonces".to_string()),
        curve_order_q: q.clone(),
        samples: vec![
            EcdsaSample {
                r: r_pt.clone(),
                s: mod_norm(&(&k + &z1 * &d_true), &q),
                z: z1,
                leaked_value: None,
            },
            EcdsaSample {
                r: r_pt,
                s: mod_norm(&(&k2 + &z2 * &d_true), &q),
                z: z2,
                leaked_value: None,
            },
        ],
        leaked_msb_bits: None,
        leaked_lsb_bits: None,
        public_key: Some(pk_obj),
        bkz_block_size: None,
    }));
    assert!(rep_distinct.witnesses.is_empty());
}

#[test]
fn rt_w14_06_and_07_rsa_prime_modulus_and_dlog_invalid_modulus_generator() {
    // RT-W14-06: small prime (101) and 2048-bit prime RSA moduli MUST emit BRK-RSA-INVALID
    // and be rejected by select_key (never accepted as valid RSA keys).
    let prime_101 = bi("101");
    let rep_small_prime = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(
        prime_101,
        bi("65537"),
    )));
    assert!(
        rep_small_prime
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-INVALID"),
        "prime n=101 must emit BRK-RSA-INVALID: {:?}",
        rep_small_prime.targets[0].checks
    );

    let prime_2048 = next_prime(&(BigInt::one() << 2047usize));
    assert!(proofoven_cryptanalysis::targeted::is_probable_prime(&prime_2048));
    let p1024 = next_prime(&((BigInt::one() << 1023usize) + (BigInt::one() << 1022usize)));
    let q1024 = next_prime(&(
        (BigInt::one() << 1023usize) + (BigInt::one() << 1022usize) + (BigInt::one() << 1021usize)
    ));
    let valid_rsa_2048 = &p1024 * &q1024;
    assert!(valid_rsa_2048.bits() >= 2048);
    let rep_prime_2048 = audit_one(ConcreteTarget::RsaKey(RsaKeyTarget::public(
        prime_2048.clone(),
        bi("65537"),
    )));
    assert!(
        rep_prime_2048
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-INVALID"),
        "2048-bit prime RSA modulus must emit BRK-RSA-INVALID: {:?}",
        rep_prime_2048.targets[0].checks
    );
    let mut b_rsa = AttackBudget::default();
    let (_, sel_rsa) = select_key(
        &[
            KeyCandidate {
                id: "prime_2048".to_string(),
                target: ConcreteTarget::RsaKey(RsaKeyTarget::public(prime_2048, bi("65537"))),
            },
            KeyCandidate {
                id: "valid_rsa_2048".to_string(),
                target: ConcreteTarget::RsaKey(RsaKeyTarget::public(valid_rsa_2048, bi("65537"))),
            },
        ],
        &SelectionPolicy::default(),
        &mut b_rsa,
    );
    assert_eq!(sel_rsa.selected.as_deref(), Some("valid_rsa_2048"));
    assert!(sel_rsa.rejected.iter().any(|r| r.id == "prime_2048"));

    // RT-W14-07: p = 2^2048 with g = 2 (gcd > 1) or g = 3 (even composite p),
    // and odd composite p = 15 with non-unit g = 3 MUST emit W_KEY_DLOG_INVALID
    // and never pass or beat a valid safe-prime DLP key in select_key.
    let two_2048 = BigInt::one() << 2048usize;
    let invalid_dlogs = [
        ("even_non_coprime", two_2048.clone(), bi("2"), bi("3")),
        ("even_composite_mod", two_2048, bi("3"), bi("5")),
        ("non_unit_odd_mod", bi("15"), bi("3"), bi("9")),
    ];
    for (label, p, g, h) in &invalid_dlogs {
        let rep = audit_one(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
            label: Some(label.to_string()),
            p: p.clone(),
            g: g.clone(),
            h: h.clone(),
            order: None,
            order_bound: None,
        }));
        assert!(
            rep.diagnostics.iter().any(|d| d.code == "W_KEY_DLOG_INVALID"),
            "{label} must emit W_KEY_DLOG_INVALID: {:?}",
            rep.targets[0].checks
        );
        assert!(
            !rep.targets[0]
                .checks
                .iter()
                .any(|c| matches!(c.status, CheckStatus::Passed)),
            "{label} must not emit a passing check: {:?}",
            rep.targets[0].checks
        );
    }

    // Valid 256-bit safe-prime-like candidate (`p = 2*q + 1` with prime q >= 256 bits).
    let mut q_good = next_prime(&(BigInt::one() << 255usize));
    let p_good = loop {
        let cand = &q_good * bi("2") + BigInt::one();
        if proofoven_cryptanalysis::targeted::is_probable_prime(&cand) {
            break cand;
        }
        q_good = next_prime(&(&q_good + bi("2")));
    };
    let g_good = bi("4"); // subgroup of prime order q_good
    let h_good = g_good.modpow(&bi("12345"), &p_good);
    let mut b_dlp = AttackBudget::default();
    let (_, sel_dlp) = select_key(
        &[
            KeyCandidate {
                id: "broken_even_2048".to_string(),
                target: ConcreteTarget::DiscreteLog(DiscreteLogTarget {
                    label: None,
                    p: BigInt::one() << 2048usize,
                    g: bi("2"),
                    h: bi("3"),
                    order: None,
                    order_bound: None,
                }),
            },
            KeyCandidate {
                id: "good_p256".to_string(),
                target: ConcreteTarget::DiscreteLog(DiscreteLogTarget {
                    label: None,
                    p: p_good,
                    g: g_good,
                    h: h_good,
                    order: Some(q_good),
                    order_bound: None,
                }),
            },
        ],
        &SelectionPolicy::default(),
        &mut b_dlp,
    );
    assert_eq!(sel_dlp.selected.as_deref(), Some("good_p256"));
    assert!(sel_dlp.rejected.iter().any(|r| r.id == "broken_even_2048"));
}

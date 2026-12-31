//! Independent scenario matrix for the broader Mode-B RSA attack surface and
//! key-file decoders added after the initial Phase 3.5 implementation.

use num_bigint::BigInt;
use num_integer::Integer;
use proofoven_cryptanalysis::targeted::{
    audit_targets, parse_bigint, AttackBudget, AuditPolicy, ConcreteTarget, PartialPrimeHint,
    RsaBroadcastTarget, RsaCongruence, RsaKeyTarget,
};
use proofoven_cryptanalysis::targeted_keys::{load_rsa_key_file, parse_rsa_key_text};
use proofoven_lattice::{
    bellcore_fault_factor, ecm_factor, factor_from_crt_exponent, factor_from_private_exponent,
    franklin_reiter_related, pollard_pm1_factor, pollard_rho_factor, roca_fingerprint,
    williams_pp1_factor, RelatedMessageResult,
};
use std::collections::BTreeMap;
use std::path::PathBuf;

fn bi(s: &str) -> BigInt {
    parse_bigint(s).unwrap()
}

fn mod_inv(a: &BigInt, n: &BigInt) -> Option<BigInt> {
    use num_integer::Integer;
    use num_traits::One;
    let r = ((a % n) + n) % n;
    let eg = r.extended_gcd(n);
    if eg.gcd.is_one() {
        Some(((eg.x % n) + n) % n)
    } else {
        None
    }
}

fn audit(target: ConcreteTarget) -> proofoven_cryptanalysis::ConcreteAuditReport {
    let mut budget = AttackBudget::default();
    audit_targets(&[target], &AuditPolicy::default(), &mut budget)
}

fn rsa_target(p: &BigInt, q: &BigInt, e: &BigInt) -> RsaKeyTarget {
    let n = p * q;
    let phi = (p - 1) * (q - 1);
    let d = mod_inv(e, &phi).expect("e invertible modulo phi");
    let dp = mod_inv(e, &(p - 1)).expect("e invertible modulo p-1");
    let dq = mod_inv(e, &(q - 1)).expect("e invertible modulo q-1");
    let qinv = mod_inv(q, p).expect("q invertible modulo p");
    let mut key = RsaKeyTarget::public(n, e.clone());
    key.d = Some(d);
    key.dp = Some(dp);
    key.dq = Some(dq);
    key.qinv = Some(qinv);
    key
}

fn temp_path(name: &str) -> PathBuf {
    std::env::temp_dir()
        .join("proofoven_phase3_5_breadth_tests")
        .join(format!("{}_{}", std::process::id(), name))
}

fn write_temp(name: &str, bytes: &[u8]) -> PathBuf {
    let path = temp_path(name);
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).unwrap();
    }
    std::fs::write(&path, bytes).unwrap();
    path
}

// ---------------------------------------------------------------------------
// Independent factoring primitives
// ---------------------------------------------------------------------------

#[test]
fn factoring_primitives_on_multiple_known_scenarios_and_negatives() {
    // (a) Pollard p-1: 10009 - 1 = 2^3 * 3^2 * 139 (smooth in B1=200).
    let p_smooth_minus = bi("10009");
    let q = bi("1000003");
    let n = &p_smooth_minus * &q;
    let mut ops = 5_000_000u64;
    let (a, b) = pollard_pm1_factor(&n, 200, 1000, &mut ops).expect("p-1 factor");
    assert_eq!(&a * &b, n);
    assert!(a == p_smooth_minus || a == q);

    // (b) Williams p+1: 10007 + 1 = 10008 = 2^3 * 3^2 * 139.
    let p_smooth_plus = bi("10007");
    let n2 = &p_smooth_plus * &q;
    let mut ops = 5_000_000u64;
    let (a, b) = williams_pp1_factor(&n2, 200, &mut ops).expect("p+1 factor");
    assert_eq!(&a * &b, n2);

    // (c) Pollard rho on several distinct composites (balanced and unbalanced).
    for (ps, qs, seed) in [
        ("10007", "10009", 1u64),
        ("1000003", "1500007", 7),
        ("65537", "2000003", 17),
    ] {
        let p = bi(ps);
        let q = bi(qs);
        let n = &p * &q;
        let mut ops = 2_000_000u64;
        let (a, b) = pollard_rho_factor(&n, seed, &mut ops).expect("rho factor");
        assert_eq!(&a * &b, n);
        assert!(a > BigInt::from(1) && b > BigInt::from(1));
    }

    // (d) ECM on multiple primes of different bit sizes.
    for (ps, qs) in [("65537", "2000003"), ("1000003", "1500007")] {
        let p = bi(ps);
        let q = bi(qs);
        let n = &p * &q;
        let mut ops = 5_000_000u64;
        let (a, b) = ecm_factor(&n, 2000, 24, &mut ops).expect("ecm factor");
        assert_eq!(&a * &b, n);
    }

    // Negative: exhausted operation budgets must return None without fabricating factors.
    let composite = bi("10007") * bi("2000003");
    let mut ops = 0u64;
    assert!(pollard_pm1_factor(&composite, 200, 1000, &mut ops).is_none());
    let mut ops = 0u64;
    assert!(williams_pp1_factor(&composite, 200, &mut ops).is_none());
    let mut ops = 0u64;
    assert!(pollard_rho_factor(&composite, 1, &mut ops).is_none());
    let mut ops = 0u64;
    assert!(ecm_factor(&composite, 2000, 24, &mut ops).is_none());

    // Negative: prime modulus has no nontrivial factor.
    let prime = bi("1000003");
    let mut ops = 200_000u64;
    assert!(pollard_pm1_factor(&prime, 200, 1000, &mut ops).is_none());
    let mut ops = 200_000u64;
    assert!(williams_pp1_factor(&prime, 200, &mut ops).is_none());
    let mut ops = 200_000u64;
    assert!(pollard_rho_factor(&prime, 1, &mut ops).is_none());
    let mut ops = 200_000u64;
    assert!(ecm_factor(&prime, 500, 4, &mut ops).is_none());
}

// ---------------------------------------------------------------------------
// Private exponent / CRT exponent leakage
// ---------------------------------------------------------------------------

#[test]
fn d_dp_dq_recovery_across_multiple_keys_and_negative_cases() {
    for (ps, qs, es) in [
        ("10007", "10009", "65537"),
        ("1000003", "1500007", "65537"),
        ("65537", "2000003", "65537"),
        ("1000000007", "1000000009", "65537"),
    ] {
        let p = bi(ps);
        let q = bi(qs);
        let n = &p * &q;
        let e = bi(es);
        let key = rsa_target(&p, &q, &e);
        let d = key.d.as_ref().unwrap();
        let (a, b) = factor_from_private_exponent(&n, &e, d).expect("factor from d");
        assert_eq!(&a * &b, n);
        assert!(a == p || a == q);

        let (a, b) = factor_from_crt_exponent(&n, &e, key.dp.as_ref().unwrap()).expect("dp factor");
        assert_eq!(&a * &b, n);
        let (a, b) = factor_from_crt_exponent(&n, &e, key.dq.as_ref().unwrap()).expect("dq factor");
        assert_eq!(&a * &b, n);
    }

    let p = bi("10007");
    let q = bi("10009");
    let n = &p * &q;
    let e = bi("65537");
    assert!(factor_from_private_exponent(&n, &e, &bi("1")).is_none());
    assert!(factor_from_private_exponent(&n, &e, &bi("2")).is_none());
    assert!(factor_from_crt_exponent(&n, &e, &bi("1")).is_none());
    assert!(factor_from_crt_exponent(&n, &e, &bi("2")).is_none());
}

// ---------------------------------------------------------------------------
// Bellcore CRT fault attack
// ---------------------------------------------------------------------------

#[test]
fn bellcore_fault_both_branches_and_negative_cases() {
    let p = bi("10007");
    let q = bi("10009");
    let n = &p * &q;
    let e = bi("65537");
    let key = rsa_target(&p, &q, &e);
    let d = key.d.unwrap();
    let dp = key.dp.unwrap();
    let dq = key.dq.unwrap();
    let qinv = key.qinv.unwrap();
    let pinv = mod_inv(&p, &q).unwrap();
    let m = bi("1234567");

    // Fault in the q branch: signature is correct mod p, faulty mod q.
    let m1 = m.modpow(&d, &p);
    let m2 = (&m.modpow(&dq, &q) + 1) % &q;
    let h = ((&m2 - &m1) * &qinv) % &p;
    let faulty_q = &m1 + &h * &p;
    let (a, b) = bellcore_fault_factor(&n, &e, &faulty_q, &m).expect("fault-in-q factor");
    assert_eq!(&a * &b, n);

    // Fault in the p branch: signature is correct mod q, faulty mod p.
    let m2 = m.modpow(&d, &q);
    let m1 = (&m.modpow(&dp, &p) + 1) % &p;
    let h = ((&m2 - &m1) * &pinv) % &q;
    let faulty_p = &m1 + &h * &p;
    let (a, b) = bellcore_fault_factor(&n, &e, &faulty_p, &m).expect("fault-in-p factor");
    assert_eq!(&a * &b, n);

    // Negative: a correct signature and an unrelated message reveal no factor.
    let valid = m.modpow(&d, &n);
    assert!(bellcore_fault_factor(&n, &e, &valid, &m).is_none());
    assert!(bellcore_fault_factor(&n, &e, &faulty_q, &(&m + 1)).is_none());
}

// ---------------------------------------------------------------------------
// Franklin-Reiter related messages
// ---------------------------------------------------------------------------

#[test]
fn franklin_reiter_various_exponents_deltas_and_negatives() {
    let p = bi("1000003");
    let q = bi("1500007");
    let n = &p * &q;
    for es in [3u32, 5, 7] {
        let e = BigInt::from(es);
        for (ms, ds) in [("12345", "7"), ("999999", "1"), ("424242", "-3")] {
            let m = bi(ms);
            let delta = bi(ds);
            let c1 = m.modpow(&e, &n);
            let c2 = (&m + &delta).modpow(&e, &n);
            match franklin_reiter_related(&n, es, &c1, &c2, &delta) {
                Some(RelatedMessageResult::Message(got)) => assert_eq!(got, m),
                Some(RelatedMessageResult::Factor(a, b)) => {
                    assert_eq!(&a * &b, n);
                }
                None => panic!("expected recovery for e={es}, m={ms}, delta={ds}"),
            }
        }
    }

    // Negative: unrelated ciphertexts must not return the original message.
    let e = 3u32;
    let e_big = BigInt::from(e);
    let m = bi("12345");
    let c1 = m.modpow(&e_big, &n);
    let c2 = bi("54321").modpow(&e_big, &n);
    let res = franklin_reiter_related(&n, e, &c1, &c2, &bi("7"));
    assert!(
        !matches!(res, Some(RelatedMessageResult::Message(got)) if got == m),
        "unrelated ciphertexts falsely produced m"
    );
}

// ---------------------------------------------------------------------------
// Stereotyped / short-pad Coppersmith recovery
// ---------------------------------------------------------------------------

#[test]
fn stereotyped_message_recovery_multiple_and_negative() {
    // e=3, ~60-bit modulus, 8 unknown low bits.
    let p = bi("1000000007");
    let q = bi("1000000009");
    let n = &p * &q;
    let e = bi("3");
    for (prefix, bits, msg) in [
        ("0x123400", 8usize, "0x123456"),
        ("0xabcdef00", 8, "0xabcdef42"),
        ("0x100000", 4, "0x10000a"),
    ] {
        let mut key = RsaKeyTarget::public(n.clone(), e.clone());
        key.c = Some(bi(msg).modpow(&e, &n));
        key.message_prefix = Some(bi(prefix));
        key.message_prefix_shift = Some(bits);
        let rep = audit(ConcreteTarget::RsaKey(key));
        let w = rep
            .witnesses
            .iter()
            .find(|w| w.attack_id == "BRK-RSA-STEREOTYPED")
            .unwrap_or_else(|| panic!("checks={:?}", rep.targets[0].checks));
        assert!(w.recovered_secret.as_deref().unwrap().contains(&bi(msg).to_str_radix(16)));
    }

    // e=5 on a larger modulus with a small unknown suffix.
    let p5 = bi("1000003");
    let q5 = bi("1500007");
    let n5 = &p5 * &q5;
    let e5 = bi("5");
    let msg5 = bi("0x1234");
    let mut key5 = RsaKeyTarget::public(n5.clone(), e5.clone());
    key5.c = Some(msg5.modpow(&e5, &n5));
    key5.message_prefix = Some(bi("0x1230"));
    key5.message_prefix_shift = Some(4);
    let rep = audit(ConcreteTarget::RsaKey(key5));
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-STEREOTYPED"),
        "checks={:?}",
        rep.targets[0].checks
    );

    // Negative: too many unknown bits with an actually large unknown root
    // (no small root within the Coppersmith bound) must emit no witness.
    let mut neg = RsaKeyTarget::public(n.clone(), e.clone());
    let large_root = (BigInt::from(1) << 39usize) + BigInt::from(0xabcdefu32);
    let large_msg = bi("0x123400") + &large_root;
    neg.c = Some(large_msg.modpow(&e, &n));
    neg.message_prefix = Some(bi("0x123400"));
    neg.message_prefix_shift = Some(40);
    let rep = audit(ConcreteTarget::RsaKey(neg));
    assert!(
        !rep.witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-STEREOTYPED"),
        "unexpected stereotyped witness={:?}",
        rep.witnesses
    );
}

// ---------------------------------------------------------------------------
// Partial dp/dq Coppersmith (small e)
// ---------------------------------------------------------------------------

#[test]
fn partial_dp_dq_msb_lsb_four_modes_and_negative() {
    let p = bi("10007");
    let q = bi("10009");
    let n = &p * &q;
    let e = bi("5");
    let key = rsa_target(&p, &q, &e);
    let p_bits = p.bits() as usize;
    let q_bits = q.bits() as usize;
    assert_eq!(p_bits, q_bits);
    let known_bits = p_bits - 2;

    for (is_dq, is_lsb) in [(false, false), (false, true), (true, false), (true, true)] {
        let exponent = if is_dq {
            key.dq.clone().unwrap()
        } else {
            key.dp.clone().unwrap()
        };
        let hint = if is_lsb {
            let mask = (BigInt::from(1) << known_bits) - 1;
            PartialPrimeHint {
                bits: known_bits,
                value: &exponent & &mask,
                p_bits: Some(if is_dq { q_bits } else { p_bits }),
            }
        } else {
            PartialPrimeHint {
                bits: known_bits,
                value: &exponent >> 2usize,
                p_bits: Some(if is_dq { q_bits } else { p_bits }),
            }
        };
        let mut target = RsaKeyTarget::public(n.clone(), e.clone());
        match (is_dq, is_lsb) {
            (false, false) => target.partial_dp_msb = Some(hint),
            (false, true) => target.partial_dp_lsb = Some(hint),
            (true, false) => target.partial_dq_msb = Some(hint),
            (true, true) => target.partial_dq_lsb = Some(hint),
        }
        let rep = audit(ConcreteTarget::RsaKey(target));
        assert!(
            rep.witnesses
                .iter()
                .any(|w| w.attack_id == "BRK-RSA-CRT-EXPONENT-LEAK"),
            "is_dq={is_dq} is_lsb={is_lsb} checks={:?}",
            rep.targets[0].checks
        );
    }

    // Negative: deliberately wrong partial bits must not produce a factor witness.
    let bad_hint = PartialPrimeHint {
        bits: known_bits,
        value: (&key.dp.clone().unwrap() >> 2usize) ^ BigInt::from(1),
        p_bits: Some(p_bits),
    };
    let mut bad = RsaKeyTarget::public(n, e);
    bad.partial_dp_msb = Some(bad_hint);
    let rep = audit(ConcreteTarget::RsaKey(bad));
    assert!(
        !rep.witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-CRT-EXPONENT-LEAK"),
        "unexpected CRT-exponent witness={:?}",
        rep.witnesses
    );
}

// ---------------------------------------------------------------------------
// ROCA heuristic fingerprint
// ---------------------------------------------------------------------------

#[test]
fn roca_fingerprint_positive_and_negative_residues() {
    let primes = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    let mut m = BigInt::from(1);
    for p in primes {
        m *= BigInt::from(p);
    }
    // n mod M = 65537 = 65537^1.
    let positive = &m * BigInt::from(3) + BigInt::from(65537u64);
    assert!(roca_fingerprint(&positive));
    // n mod M = 1 = 65537^0.
    let exponent_zero = &m * BigInt::from(3) + BigInt::from(1);
    assert!(roca_fingerprint(&exponent_zero));
    // Multiplicative power: n mod M = 65537^2 mod M.
    let sq = BigInt::from(65537u64).modpow(&BigInt::from(2u32), &m);
    let positive_sq = &m * BigInt::from(3) + &sq;
    assert!(roca_fingerprint(&positive_sq));
    // Negative: even modulus returns false immediately; residue 3 is not in the subgroup.
    assert!(!roca_fingerprint(&(&m * BigInt::from(3) + BigInt::from(2))));
    assert!(!roca_fingerprint(&(&m * BigInt::from(3) + BigInt::from(3))));
    assert!(!roca_fingerprint(&BigInt::from(0)));
}

// ---------------------------------------------------------------------------
// Key-file decoding (all formats + negative inputs)
// ---------------------------------------------------------------------------

fn tlv(tag: u8, content: &[u8]) -> Vec<u8> {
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
    if bytes.first().is_some_and(|b| b & 0x80 != 0) {
        content.push(0);
    }
    content.extend(bytes);
    tlv(0x02, &content)
}

fn der_seq(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut content = Vec::new();
    for p in parts {
        content.extend_from_slice(p);
    }
    tlv(0x30, &content)
}

fn b64(bytes: &[u8]) -> String {
    const T: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [chunk[0], *chunk.get(1).unwrap_or(&0), *chunk.get(2).unwrap_or(&0)];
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

fn rsa_oid() -> Vec<u8> {
    tlv(
        0x06,
        &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01],
    )
}

fn test_key_material() -> (
    BigInt,
    BigInt,
    BigInt,
    BigInt,
    BigInt,
    BigInt,
    BigInt,
    BigInt,
    BigInt,
    Vec<u8>,
) {
    let p = bi("1000003");
    let q = bi("1000007");
    let n = &p * &q;
    let e = bi("65537");
    let d = mod_inv(&e, &((&p - 1) * (&q - 1))).unwrap();
    let dp = mod_inv(&e, &(&p - 1)).unwrap();
    let dq = mod_inv(&e, &(&q - 1)).unwrap();
    let qinv = mod_inv(&q, &p).unwrap();
    let pub_seq = der_seq(&[der_int(&n), der_int(&e)]);
    (p, q, n, e, d, dp, dq, qinv, bi("0"), pub_seq)
}

#[test]
fn keyfile_all_formats_roundtrip_and_negative_inputs() {
    let (_p, _q, n, e, d, dp, dq, qinv, version, pub_seq) = test_key_material();

    // PKCS#1 private key sequence.
    let priv_seq = der_seq(&[
        der_int(&version),
        der_int(&n),
        der_int(&e),
        der_int(&d),
        der_int(&bi("1000003")),
        der_int(&bi("1000007")),
        der_int(&dp),
        der_int(&dq),
        der_int(&qinv),
    ]);

    // SPKI PUBLIC KEY.
    let spki = der_seq(&[
        der_seq(&[rsa_oid(), tlv(0x05, &[])]),
        tlv(0x03, &{
            let mut b = vec![0];
            b.extend(&pub_seq);
            b
        }),
    ]);
    let spki_pem = format!(
        "-----BEGIN PUBLIC KEY-----\n{}\n-----END PUBLIC KEY-----\n",
        b64(&spki)
    );
    let parsed = parse_rsa_key_text(&spki_pem).unwrap();
    assert_eq!((parsed.n.clone(), parsed.e.clone()), (n.clone(), e.clone()));

    // PKCS#1 RSA PUBLIC KEY.
    let pkcs1_pub_pem = format!(
        "-----BEGIN RSA PUBLIC KEY-----\n{}\n-----END RSA PUBLIC KEY-----\n",
        b64(&pub_seq)
    );
    let parsed = parse_rsa_key_text(&pkcs1_pub_pem).unwrap();
    assert_eq!(parsed.n, n);

    // PKCS#1 RSA PRIVATE KEY.
    let pkcs1_priv_pem = format!(
        "-----BEGIN RSA PRIVATE KEY-----\n{}\n-----END RSA PRIVATE KEY-----\n",
        b64(&priv_seq)
    );
    let parsed = parse_rsa_key_text(&pkcs1_priv_pem).unwrap();
    assert_eq!(parsed.d, Some(d.clone()));
    assert_eq!(parsed.dp, Some(dp.clone()));
    assert_eq!(parsed.dq, Some(dq.clone()));
    assert_eq!(parsed.qinv, Some(qinv.clone()));

    // PKCS#8 PRIVATE KEY.
    let pkcs8 = der_seq(&[
        der_int(&version),
        der_seq(&[rsa_oid(), tlv(0x05, &[])]),
        tlv(0x04, &priv_seq),
    ]);
    let pkcs8_pem = format!(
        "-----BEGIN PRIVATE KEY-----\n{}\n-----END PRIVATE KEY-----\n",
        b64(&pkcs8)
    );
    let parsed = parse_rsa_key_text(&pkcs8_pem).unwrap();
    assert_eq!(parsed.d, Some(d.clone()));

    // Raw DER for public and PKCS#8 private.
    let raw_pub = write_temp("raw_pub.der", &pub_seq);
    let doc = load_rsa_key_file(&raw_pub, &BTreeMap::new()).unwrap();
    assert_eq!(doc.targets.len(), 1);
    let raw_priv = write_temp("raw_priv.der", &pkcs8);
    let doc = load_rsa_key_file(&raw_priv, &BTreeMap::new()).unwrap();
    let ConcreteTarget::RsaKey(key) = &doc.targets[0] else {
        panic!("expected RSA target");
    };
    assert_eq!(key.d, Some(d.clone()));

    // OpenSSH ssh-rsa public key.
    let mut blob = Vec::new();
    let push_str = |blob: &mut Vec<u8>, s: &[u8]| {
        blob.extend((s.len() as u32).to_be_bytes());
        blob.extend_from_slice(s);
    };
    push_str(&mut blob, b"ssh-rsa");
    push_str(&mut blob, &e.to_bytes_be().1);
    let mut nbytes = n.to_bytes_be().1;
    if nbytes.first().is_some_and(|b| b & 0x80 != 0) {
        nbytes.insert(0, 0);
    }
    push_str(&mut blob, &nbytes);
    let ssh = format!("ssh-rsa {} comment@host", b64(&blob));
    assert_eq!(parse_rsa_key_text(&ssh).unwrap().n, n);

    // Negative inputs: encrypted key, non-RSA OID, malformed base64, truncated DER, non-RSA SSH.
    let encrypted = "-----BEGIN ENCRYPTED PRIVATE KEY-----\nAAAA\n-----END ENCRYPTED PRIVATE KEY-----\n";
    assert!(parse_rsa_key_text(encrypted).is_err());
    let ec_oid = tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);
    let ec_spki = der_seq(&[der_seq(&[ec_oid, tlv(0x05, &[])]), tlv(0x03, &[0])]);
    let ec_pem = format!(
        "-----BEGIN PUBLIC KEY-----\n{}\n-----END PUBLIC KEY-----\n",
        b64(&ec_spki)
    );
    assert!(parse_rsa_key_text(&ec_pem).is_err());
    let bad_b64 = "-----BEGIN RSA PUBLIC KEY-----\n!!!!\n-----END RSA PUBLIC KEY-----\n";
    assert!(parse_rsa_key_text(bad_b64).is_err());
    let truncated = write_temp("truncated.der", &[0x30, 0x82, 0x01]);
    assert!(load_rsa_key_file(&truncated, &BTreeMap::new()).is_err());
    let ed_ssh = "ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIOMqqnkVzrm0SdG6UOoqKLsabgH5C9okWi0dh2l9GKJl";
    assert!(parse_rsa_key_text(ed_ssh).is_err());

    // Param overrides are applied through load_rsa_key_file.
    let pem_path = write_temp("key.pem", pkcs1_pub_pem.as_bytes());
    let mut params = BTreeMap::new();
    params.insert("e".to_string(), "17".to_string());
    let doc = load_rsa_key_file(&pem_path, &params).unwrap();
    let ConcreteTarget::RsaKey(key) = &doc.targets[0] else {
        panic!("expected RSA target");
    };
    assert_eq!(key.e, bi("17"));
}

// ---------------------------------------------------------------------------
// Audit-level integration, horizons and no false positives
// ---------------------------------------------------------------------------

#[test]
fn audit_detects_supplied_d_dp_dq_bellcore_and_honest_horizon() {
    let p = bi("10007");
    let q = bi("10009");
    let n = &p * &q;
    let e = bi("65537");

    // Full private key material: both d and dp/dq attacks should be reported.
    let key = rsa_target(&p, &q, &e);
    let rep = audit(ConcreteTarget::RsaKey(key));
    for id in [
        "BRK-RSA-D-LEAK",
        "BRK-RSA-CRT-EXPONENT-LEAK",
    ] {
        assert!(
            rep.witnesses.iter().any(|w| w.attack_id == id && w.reexecuted_verified),
            "missing {id}; witnesses={:?}",
            rep.witnesses
        );
    }
    let horizon = &rep.targets[0].horizon;
    assert!(horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("private exponent d")));
    assert!(horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("dp")));

    // Public-only target with irrelevant CSR fields produces no false witnesses.
    let mut clean = RsaKeyTarget::public(n, e);
    clean.c = Some(bi("42"));
    let rep = audit(ConcreteTarget::RsaKey(clean));
    assert!(!rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-BELLCORE"));
    assert!(!rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-FRANKLIN-REITER"));
}

#[test]
fn exhausted_budget_skips_new_attacks_without_false_witnesses() {
    let p = bi("1000003");
    let q = bi("1500007");
    let n = &p * &q;
    let mut key = RsaKeyTarget::public(n, bi("65537"));
    key.c = Some(bi("12345"));
    key.related_c = Some(bi("123456"));
    key.related_delta = Some(bi("1"));
    let mut budget = AttackBudget {
        max_ops: 1,
        used_ops: 0,
        max_lattice_dim: 48,
    };
    let rep = audit_targets(
        &[ConcreteTarget::RsaKey(key)],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep.witnesses.is_empty(), "witnesses={:?}", rep.witnesses);
    let bounds = &rep.targets[0].horizon.horizon_bounds;
    assert!(
        bounds.contains("budget") || bounds.contains("exhausted"),
        "bounds={bounds}"
    );
    let mut b = AttackBudget {
        max_ops: 1,
        used_ops: 0,
        max_lattice_dim: 48,
    };
    let rep2 = audit_targets(
        &[ConcreteTarget::RsaKey(RsaKeyTarget::public(
            bi("1000000016000000063"), // composite 1000000007 * 1000000009 (prime rejected by RT-W14-06)
            bi("65537"),
        ))],
        &AuditPolicy::default(),
        &mut b,
    );
    assert!(rep2.witnesses.is_empty());
    let horizon = &rep2.targets[0].horizon;
    assert!(
        horizon.horizon_bounds.to_lowercase().contains("budget")
            || horizon
                .horizon_bounds
                .to_lowercase()
                .contains("skipped"),
        "bounds={}",
        horizon.horizon_bounds
    );
}

// ---------------------------------------------------------------------------
// Wave 1 additions: Boneh-Durfee, SQUFOF, product-tree batch GCD, partial d,
// X.509 certificate SPKI, OpenSSH private key.
// ---------------------------------------------------------------------------

#[test]
fn boneh_durfee_audit_recovers_small_d_and_rejects_strong_key() {
    // 256-bit N with balanced primes and d = 0x3619699cfe1988ad9 (66 bits,
    // delta ~= 0.258 > Wiener's 1/4 bound but < Boneh-Durfee's 0.292).
    // e is ~N/16 so the modular multiplier k is ~N^0.238.
    let p = bi("0x80000000000000000000123456789af5");
    let q = bi("0x10000000000000000000098765432114d");
    let n = bi("0x800000000000000000005e6f8091a39b800000000ad77d74336c4ed0ac6ae0b1");
    let e = bi("0x0304756a7040788e4e4809e9940c93afd2743ff75de9a08ff6fae733e6eec529");
    let d = bi("0x3619699cfe1988ad9");
    assert_eq!(&p * &q, n);
    assert_eq!((&e * &d) % ((&p - 1) * (&q - 1)), BigInt::from(1));

    let rep = audit(ConcreteTarget::RsaKey(RsaKeyTarget::public(
        n.clone(),
        e.clone(),
    )));
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-RSA-BONEH-DURFEE")
        .unwrap_or_else(|| panic!("witnesses={:?}", rep.witnesses));
    assert!(w.reexecuted_verified);
    assert!(w.recovered_secret.as_deref().unwrap().contains(&format!("{:x}", d)));
    assert!(rep.targets[0]
        .horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("Boneh-Durfee")));

    // Strong 2048-bit key must not produce a false Boneh-Durfee witness.
    let strong_n = (BigInt::from(1u8) << 2047usize)
        + BigInt::from(12345u32)
        | BigInt::from(1u32);
    let mut budget = AttackBudget {
        max_ops: 20_000_000,
        used_ops: 0,
        max_lattice_dim: 48,
    };
    let rep2 = audit_targets(
        &[ConcreteTarget::RsaKey(RsaKeyTarget::public(
            strong_n,
            bi("65537"),
        ))],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(!rep2
        .witnesses
        .iter()
        .any(|w| w.attack_id == "BRK-RSA-BONEH-DURFEE"));
}

#[test]
fn squfof_direct_and_budget_negative_cases() {
    use proofoven_lattice::squfof_factor;
    for (ps, qs) in [
        ("41", "271"),
        ("10007", "10009"),
        ("1000003", "1500007"),
        ("65537", "2000003"),
    ] {
        let p = bi(ps);
        let q = bi(qs);
        let n = &p * &q;
        let mut ops = 5_000_000u64;
        let (a, b) = squfof_factor(&n, &mut ops).expect("squfof factor");
        assert_eq!(&a * &b, n);
    }
    let mut ops = 0u64;
    assert!(squfof_factor(&(bi("10007") * bi("10009")), &mut ops).is_none());
    let mut ops = 100_000u64;
    assert!(squfof_factor(&bi("1000003"), &mut ops).is_none());
    let mut ops = 1_000_000u64;
    if let Some((a, b)) = squfof_factor(&(bi("10007") * bi("10009") * bi("5")), &mut ops) {
        assert_eq!(&a * &b, bi("10007") * bi("10009") * bi("5"));
        assert!(a > bi("1") && b > bi("1"));
    }
}

#[test]
fn product_tree_batch_gcd_many_moduli_and_audit() {
    use proofoven_cryptanalysis::targeted::batch_gcd_shared_factors;
    let p = bi("1000003");
    let r = bi("1500007");
    let qs = [
        bi("2000003"),
        bi("3000017"),
        bi("4000037"),
        bi("5000011"),
        bi("6000011"),
        bi("7000003"),
    ];
    let mut moduli: Vec<BigInt> = qs.iter().map(|q| &p * q).collect();
    moduli.push(&r * bi("8000009"));
    let shared = batch_gcd_shared_factors(&moduli);
    for (i, m) in moduli.iter().enumerate() {
        if i < qs.len() {
            assert_eq!(shared[i].as_ref(), Some(&p), "index {i}");
            assert!((moduli[i].clone() / &p) * &p == *m);
        } else {
            assert!(shared[i].is_none(), "index {i}");
        }
    }
    let rep = audit(ConcreteTarget::RsaModuli(
        proofoven_cryptanalysis::targeted::RsaModuliTarget {
            label: Some("many".to_string()),
            moduli,
        },
    ));
    let gcd_witnesses: Vec<_> = rep
        .witnesses
        .iter()
        .filter(|w| w.attack_id == "BRK-RSA-GCD")
        .collect();
    assert_eq!(gcd_witnesses.len(), qs.len());
    assert!(gcd_witnesses.iter().all(|w| w.reexecuted_verified));
    assert!(rep.targets[0]
        .horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("product-tree batch-GCD")));
}

#[test]
fn partial_d_msb_and_lsb_hints_recover_and_negative() {
    // MSB partial d: e = 65537, unknown low 8 bits.
    let p = bi("1000003");
    let q = bi("1500007");
    let n = &p * &q;
    let e = bi("65537");
    let d = mod_inv(&e, &((&p - 1) * (&q - 1))).unwrap();
    let d_bits = d.bits() as usize;
    let known = d_bits - 8;
    let mut key = RsaKeyTarget::public(n.clone(), e.clone());
    key.partial_d_msb = Some(PartialPrimeHint {
        bits: known,
        value: &d >> 8usize,
        p_bits: Some(d_bits),
    });
    let rep = audit(ConcreteTarget::RsaKey(key));
    assert!(
        rep.witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-D-LEAK"),
        "checks={:?}",
        rep.targets[0].checks
    );

    // LSB partial d: small e = 5, unknown high 8 bits.
    let e5 = bi("5");
    let d5 = mod_inv(&e5, &((&p - 1) * (&q - 1))).unwrap();
    let d5_bits = d5.bits() as usize;
    let keep = d5_bits - 8;
    let mask = (bi("1") << keep) - bi("1");
    let mut key5 = RsaKeyTarget::public(n.clone(), e5.clone());
    key5.partial_d_lsb = Some(PartialPrimeHint {
        bits: keep,
        value: &d5 & &mask,
        p_bits: Some(d5_bits),
    });
    let rep5 = audit(ConcreteTarget::RsaKey(key5));
    assert!(
        rep5.witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-D-LEAK"),
        "checks={:?}",
        rep5.targets[0].checks
    );

    // Negative wrong MSB hint must not emit a D-leak witness.
    let mut bad = RsaKeyTarget::public(n, e);
    bad.partial_d_msb = Some(PartialPrimeHint {
        bits: known,
        value: (&d >> 8usize) ^ BigInt::from(1),
        p_bits: Some(d_bits),
    });
    let rep_bad = audit(ConcreteTarget::RsaKey(bad));
    assert!(
        !rep_bad
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-D-LEAK"),
        "witnesses={:?}",
        rep_bad.witnesses
    );
}

#[test]
fn keyfile_x509_certificate_and_openssh_private_key_parse() {
    let (p, q, n, e, d, dp, dq, qinv, _version, pub_seq) = test_key_material();
    // Minimal X.509 v1 certificate with omitted version and RSA SPKI.
    let spki = der_seq(&[
        der_seq(&[rsa_oid(), tlv(0x05, &[])]),
        tlv(0x03, &{
            let mut b = vec![0];
            b.extend(&pub_seq);
            b
        }),
    ]);
    let tbs_v1 = der_seq(&[
        der_int(&BigInt::from(1)),
        der_seq(&[]), // signature algorithm
        der_seq(&[]), // issuer
        der_seq(&[]), // validity
        der_seq(&[]), // subject
        spki.clone(),
    ]);
    let cert_v1 = der_seq(&[tbs_v1, der_seq(&[]), tlv(0x03, &[0])]);
    let cert_pem = format!(
        "-----BEGIN CERTIFICATE-----\n{}\n-----END CERTIFICATE-----\n",
        b64(&cert_v1)
    );
    let parsed = parse_rsa_key_text(&cert_pem).unwrap();
    assert_eq!(parsed.n, n);
    assert_eq!(parsed.e, e);

    // v3 certificate with explicit [0] version.
    let tbs_v3 = der_seq(&[
        tlv(0xa0, &der_int(&BigInt::from(2))),
        der_int(&BigInt::from(7)),
        der_seq(&[]),
        der_seq(&[]),
        der_seq(&[]),
        der_seq(&[]),
        spki,
    ]);
    let cert_v3 = der_seq(&[tbs_v3, der_seq(&[]), tlv(0x03, &[0])]);
    let der_path = write_temp("cert.der", &cert_v3);
    let doc = load_rsa_key_file(&der_path, &BTreeMap::new()).unwrap();
    let ConcreteTarget::RsaKey(key) = &doc.targets[0] else {
        panic!("expected RSA");
    };
    assert_eq!(key.n, n);

    // OpenSSH private key (openssh-key-v1, cipher none).
    let mut blob = b"openssh-key-v1\0".to_vec();
    let push_string = |blob: &mut Vec<u8>, s: &[u8]| {
        blob.extend((s.len() as u32).to_be_bytes());
        blob.extend_from_slice(s);
    };
    let push_u32 = |blob: &mut Vec<u8>, v: u32| blob.extend(v.to_be_bytes());
    push_string(&mut blob, b"none");
    push_string(&mut blob, b"none");
    push_string(&mut blob, b"");
    push_u32(&mut blob, 1);
    // public key blob (ssh-rsa e n)
    let mut pub_blob = Vec::new();
    let mpint = |blob: &mut Vec<u8>, x: &BigInt| {
        let mut b = x.to_bytes_be().1;
        if b.first().is_some_and(|v| v & 0x80 != 0) {
            b.insert(0, 0);
        }
        blob.extend((b.len() as u32).to_be_bytes());
        blob.extend_from_slice(&b);
    };
    push_string(&mut pub_blob, b"ssh-rsa");
    mpint(&mut pub_blob, &e);
    mpint(&mut pub_blob, &n);
    push_string(&mut blob, &pub_blob);
    // private section
    let mut priv_blob = Vec::new();
    push_u32(&mut priv_blob, 0x1234_5678);
    push_u32(&mut priv_blob, 0x1234_5678);
    push_string(&mut priv_blob, b"ssh-rsa");
    mpint(&mut priv_blob, &n);
    mpint(&mut priv_blob, &e);
    mpint(&mut priv_blob, &d);
    mpint(&mut priv_blob, &qinv);
    mpint(&mut priv_blob, &p);
    mpint(&mut priv_blob, &q);
    push_string(&mut priv_blob, b"comment");
    push_string(&mut blob, &priv_blob);
    let ssh_priv = format!(
        "-----BEGIN OPENSSH PRIVATE KEY-----\n{}\n-----END OPENSSH PRIVATE KEY-----\n",
        b64(&blob)
    );
    let parsed = parse_rsa_key_text(&ssh_priv).unwrap();
    assert_eq!(parsed.n, n);
    assert_eq!(parsed.d, Some(d));
    assert_eq!(parsed.p, Some(p));
    assert_eq!(parsed.q, Some(q));
    assert_eq!(parsed.dp, Some(dp));
    assert_eq!(parsed.dq, Some(dq));
    assert_eq!(parsed.qinv, Some(qinv));

    // Encrypted OpenSSH private key is rejected explicitly.
    let mut enc = b"openssh-key-v1\0".to_vec();
    push_string(&mut enc, b"aes256-ctr");
    push_string(&mut enc, b"bcrypt");
    push_string(&mut enc, b"");
    let enc_pem = format!(
        "-----BEGIN OPENSSH PRIVATE KEY-----\n{}\n-----END OPENSSH PRIVATE KEY-----\n",
        b64(&enc)
    );
    assert!(parse_rsa_key_text(&enc_pem).is_err());
}

#[test]
fn linear_padded_hastad_broadcast_recovers_message_and_negative() {
    let e = 3u32;
    let m = bi("42");
    let mods = [bi("1009"), bi("1013"), bi("1019"), bi("1021"), bi("1031")];
    let pads = [
        (bi("2"), bi("5")),
        (bi("3"), bi("7")),
        (bi("5"), bi("11")),
        (bi("7"), bi("13")),
        (bi("11"), bi("17")),
    ];
    let pairs: Vec<_> = mods
        .iter()
        .zip(pads.iter())
        .map(|(n, (a, b))| {
            let x = a * &m + b;
            RsaCongruence {
                c: x.modpow(&BigInt::from(e), n),
                n: n.clone(),
                a: Some(a.clone()),
                b: Some(b.clone()),
            }
        })
        .collect();
    let rep = audit(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("linear".to_string()),
        e,
        pairs: pairs.clone(),
    }));
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-RSA-HASTAD")
        .unwrap_or_else(|| panic!("checks={:?}", rep.targets[0].checks));
    assert!(w.reexecuted_verified);
    assert!(w.summary.contains("linearly-padded"));
    assert!(w.recovered_secret.as_deref().unwrap().contains("2a"));

    // Negative: unrelated ciphertexts under different affine pads must not recover m.
    let bad_pairs: Vec<_> = mods
        .iter()
        .zip(pads.iter())
        .enumerate()
        .map(|(i, (n, (a, b)))| RsaCongruence {
            c: (a * bi(&(999 + i * 7).to_string()) + b).modpow(&BigInt::from(e), n),
            n: n.clone(),
            a: Some(a.clone()),
            b: Some(b.clone()),
        })
        .collect();
    let rep_bad = audit(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("linear_bad".to_string()),
        e,
        pairs: bad_pairs,
    }));
    assert!(
        !rep_bad
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-RSA-HASTAD"),
        "unexpected witness={:?}",
        rep_bad.witnesses
    );

    // Plain broadcast still works with default a=1,b=0.
    let plain_pairs: Vec<_> = mods
        .iter()
        .map(|n| RsaCongruence {
            c: m.modpow(&BigInt::from(e), n),
            n: n.clone(),
            a: None,
            b: None,
        })
        .collect();
    let rep_plain = audit(ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("plain".to_string()),
        e,
        pairs: plain_pairs,
    }));
    assert!(rep_plain.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-HASTAD"));
}

#[test]
fn multi_prime_rsa_crt_validation_and_witness() {
    let p = bi("10007");
    let q = bi("10009");
    let r = bi("10037");
    let n = &p * &q * &r;
    let e = bi("65537");
    let lcm = {
        let p1 = &p - bi("1");
        let q1 = &q - bi("1");
        let r1 = &r - bi("1");
        let l1 = (&p1 * &q1) / p1.gcd(&q1);
        (&l1 * &r1) / l1.gcd(&r1)
    };
    let d = mod_inv(&e, &lcm).unwrap();
    let mut key = RsaKeyTarget::public(n.clone(), e.clone());
    key.primes = vec![p.clone(), q.clone(), r.clone()];
    key.d = Some(d.clone());
    let rep = audit(ConcreteTarget::RsaKey(key));
    assert!(
        rep.targets[0].checks.iter().any(|c| {
            c.name == "RSA CRT key consistency"
                && c.detail.contains("3 probable primes")
        }),
        "checks={:?}",
        rep.targets[0].checks
    );
    assert!(!rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));

    // Invalid multi-prime product must emit a CRT witness.
    let mut bad = RsaKeyTarget::public(n, e);
    bad.primes = vec![p, q.clone(), q];
    let rep_bad = audit(ConcreteTarget::RsaKey(bad));
    assert!(rep_bad.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));
}

#[test]
fn dlog_pollard_rho_fallback_for_large_explicit_order() {
    use proofoven_cryptanalysis::targeted::{audit_targets, DiscreteLogTarget};
    // Safe prime p = 2*q + 1, q = 16777259 (> 2^24), g = 4 has order q, h = g^1234567.
    let p = bi("33554519");
    let q = bi("16777259");
    let g = bi("4");
    let h = bi("16546656");
    let target = ConcreteTarget::DiscreteLog(DiscreteLogTarget {
        label: Some("large_prime_order".to_string()),
        g,
        h,
        p,
        order: Some(q),
        order_bound: None,
    });
    let mut policy = AuditPolicy::default();
    policy.max_dlog_order_bits = 10;
    let mut budget = AttackBudget::default();
    let rep = audit_targets(&[target], &policy, &mut budget);
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-DLP-SMALL")
        .unwrap_or_else(|| panic!("checks={:?}", rep.targets[0].checks));
    assert!(w.reexecuted_verified);
    assert!(w.recovered_secret.as_deref().unwrap().contains("12d687"));
    assert!(rep.targets[0]
        .horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("Pollard-rho memoryless fallback")));
}

#[test]
fn target_json_parses_linear_broadcast_padding_and_multiprime_primes() {
    use proofoven_cryptanalysis::targeted::parse_targets_json;
    let broadcast = r#"{
        "kind":"rsa_broadcast","label":"lin","e":3,
        "pairs":[
            {"c":"0x1","n":"0x3f1","a":"0x2","b":"0x5"},
            {"c":"0x2","n":"0x3f5"}
        ]
    }"#;
    let parsed = parse_targets_json(broadcast).unwrap();
    let ConcreteTarget::RsaBroadcast(b) = &parsed[0] else {
        panic!("expected broadcast");
    };
    assert_eq!(b.pairs[0].a, Some(bi("0x2")));
    assert_eq!(b.pairs[0].b, Some(bi("0x5")));
    assert_eq!(b.pairs[1].a, None);
    assert_eq!(b.pairs[1].b, None);

    let multiprime = r#"{
        "kind":"rsa_key","n":"0xf6b20c39","e":"0x10001",
        "primes":["0x2717","0x2719","0x2735"]
    }"#;
    let parsed = parse_targets_json(multiprime).unwrap();
    let ConcreteTarget::RsaKey(k) = &parsed[0] else {
        panic!("expected rsa_key");
    };
    assert_eq!(k.primes.len(), 3);
    assert_eq!(k.primes[0], bi("0x2717"));

    let common = r#"{
        "kind":"rsa_common_modulus","label":"cm_json",
        "n":"0x5f8523f","e1":"0x3","c1":"0x1","e2":"0x5","c2":"0x2"
    }"#;
    let parsed = parse_targets_json(common).unwrap();
    let ConcreteTarget::RsaCommonModulus(cm) = &parsed[0] else {
        panic!("expected rsa_common_modulus");
    };
    assert_eq!(cm.n, bi("0x5f8523f"));
    assert_eq!(cm.e2, bi("0x5"));
}

#[test]
fn cfrac_factor_direct_and_audit_witness() {
    use proofoven_lattice::cfrac_factor;
    for (ps, qs) in [("41", "271"), ("10007", "10009"), ("1000003", "1500007")] {
        let p = bi(ps);
        let q = bi(qs);
        let n = &p * &q;
        let mut ops = 5_000_000u64;
        let (a, b) = cfrac_factor(&n, &mut ops).expect("cfrac factor");
        assert_eq!(&a * &b, n);
    }
    let mut ops = 0u64;
    assert!(cfrac_factor(&(bi("10007") * bi("10009")), &mut ops).is_none());
    let mut ops = 100_000u64;
    assert!(cfrac_factor(&bi("1000003"), &mut ops).is_none());

    let e = bi("65537");
    let mut key = RsaKeyTarget::public(bi("1000003") * bi("1500007"), e);
    key.label = Some("cfrac".to_string());
    let rep = audit(ConcreteTarget::RsaKey(key));
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CFRAC"),
        "witnesses={:?}",
        rep.witnesses
    );
}

#[test]
fn common_modulus_attack_coprime_and_gcd_exponents() {
    use proofoven_cryptanalysis::targeted::RsaCommonModulusTarget;
    let p = bi("10007");
    let q = bi("10009");
    let n = &p * &q;
    let m = bi("12345");

    // Coprime exponents e1=3, e2=5.
    let e1 = bi("3");
    let e2 = bi("5");
    let c1 = m.modpow(&e1, &n);
    let c2 = m.modpow(&e2, &n);
    let rep = audit(ConcreteTarget::RsaCommonModulus(RsaCommonModulusTarget {
        label: Some("cm".to_string()),
        n: n.clone(),
        c1: c1.clone(),
        e1: e1.clone(),
        c2: c2.clone(),
        e2: e2.clone(),
    }));
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-RSA-COMMON-MODULUS")
        .unwrap_or_else(|| panic!("checks={:?}", rep.targets[0].checks));
    assert!(w.reexecuted_verified);
    assert!(w.recovered_secret.as_deref().unwrap().contains("3039"));

    // Exponents with gcd = 3 where m_small^3 < n (small exact root).
    let m_small = bi("42");
    let e3 = bi("6");
    let rep_g = audit(ConcreteTarget::RsaCommonModulus(RsaCommonModulusTarget {
        label: Some("cm_gcd".to_string()),
        n: n.clone(),
        c1: m_small.modpow(&e1, &n),
        e1,
        c2: m_small.modpow(&e3, &n),
        e2: e3,
    }));
    assert!(rep_g.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-COMMON-MODULUS"));

    // Negative: unrelated ciphertext does not verify.
    let rep_bad = audit(ConcreteTarget::RsaCommonModulus(RsaCommonModulusTarget {
        label: Some("cm_bad".to_string()),
        n,
        c1: bi("999"),
        e1: bi("3"),
        c2,
        e2: bi("5"),
    }));
    assert!(!rep_bad
        .witnesses
        .iter()
        .any(|w| w.attack_id == "BRK-RSA-COMMON-MODULUS"));
}

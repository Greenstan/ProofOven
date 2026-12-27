use num_bigint::BigInt;
use proofoven_cryptanalysis::targeted::{
    apply_target_params, audit_targets, parse_bigint, parse_targets_json, select_key, AttackBudget,
    AuditPolicy, CheckStatus, ConcreteTarget, CustomSBoxTarget, DiscreteLogTarget, EcdsaHnpTarget,
    EcdsaSample, KeyCandidate, RsaBroadcastTarget, RsaCongruence, RsaKeyTarget, RsaModuliTarget,
    SelectionPolicy, SmallLweTarget,
};
use std::collections::BTreeMap;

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

fn audit(targets: &[ConcreteTarget]) -> proofoven_cryptanalysis::ConcreteAuditReport {
    let mut budget = AttackBudget::default();
    audit_targets(targets, &AuditPolicy::default(), &mut budget)
}

#[test]
fn rsa_wiener_recovered_and_independently_verified() {
    // N = 1000003 * 1500007 with small private exponent d = 5.
    let p = bi("1000003");
    let q = bi("1500007");
    let n = &p * &q;
    let phi = (&p - BigInt::from(1)) * (&q - BigInt::from(1));
    let d = bi("5");
    let e = mod_inv(&d, &phi).unwrap();
    let target = ConcreteTarget::RsaKey(RsaKeyTarget::public(n, e));
    let rep = audit(&[target]);
    assert!(rep.verdict == proofoven_ir::OvenVerdict::Burnt);
    let w = rep.witnesses.iter().find(|w| w.attack_id == "BRK-RSA-WIENER").expect("wiener witness");
    assert!(w.reexecuted_verified);
}

#[test]
fn rsa_hastad_broadcast_recovers_message() {
    let m = bi("42");
    let e = 3u32;
    let mods = [bi("10007"), bi("10009"), bi("10037")];
    let pairs = mods
        .iter()
        .map(|n| RsaCongruence {
            c: m.modpow(&BigInt::from(e), n),
            n: n.clone(),
        })
        .collect();
    let rep = audit(&[ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("bcast".to_string()),
        e,
        pairs,
    })]);
    let w = rep.witnesses.iter().find(|w| w.attack_id == "BRK-RSA-HASTAD").expect("hastad witness");
    assert!(w.recovered_secret.as_deref().unwrap().contains("2a"));
}

#[test]
fn rsa_batch_gcd_recovers_shared_prime() {
    let p = bi("1000003");
    let q1 = bi("2000003");
    let q2 = bi("3000017");
    let n1 = &p * &q1;
    let n2 = &p * &q2;
    let mut budget = AttackBudget::default();
    let rep = audit_targets(
        &[
            ConcreteTarget::RsaKey(RsaKeyTarget {
                label: Some("a".to_string()),
                ..RsaKeyTarget::public(n1, bi("65537"))
            }),
            ConcreteTarget::RsaKey(RsaKeyTarget {
                label: Some("b".to_string()),
                ..RsaKeyTarget::public(n2, bi("65537"))
            }),
        ],
        &AuditPolicy::default(),
        &mut budget,
    );
    let hits: Vec<_> = rep.witnesses.iter().filter(|w| w.attack_id == "BRK-RSA-GCD").collect();
    assert_eq!(hits.len(), 2, "each key should receive a batch-GCD witness: {:?}", rep.witnesses);
    assert!(hits.iter().all(|w| w.reexecuted_verified));
}

#[test]
fn rsa_moduli_batch_gcd_and_crt_validation() {
    let p = bi("10007");
    let q1 = bi("10009");
    let q2 = bi("10037");
    let rep = audit(&[ConcreteTarget::RsaModuli(RsaModuliTarget {
        label: None,
        moduli: vec![&p * &q1, &p * &q2],
    })]);
    assert!(rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-GCD"));

    // Inconsistent CRT key material is caught without needing factoring.
    let mut key = RsaKeyTarget::public(&p * &q1, bi("17"));
    key.p = Some(p.clone());
    key.q = Some(q1.clone());
    key.d = Some(bi("12345"));
    let rep = audit(&[ConcreteTarget::RsaKey(key)]);
    assert!(rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));
}

#[test]
fn rsa_coppersmith_partial_msb_recovers_factor() {
    // p = 0x40000000000000000000000000000007 (127 bits); q is a far-away 132-bit prime
    // so Fermat's close-prime check cannot recover the factors, only Coppersmith can.
    let p = bi("0x40000000000000000000000000000007");
    let q = bi("0xc00000000000000000000000000003043");
    let n = &p * &q;
    let mut key = RsaKeyTarget::public(n, bi("65537"));
    key.partial_p_msb = Some(proofoven_cryptanalysis::targeted::PartialPrimeHint {
        bits: 80,
        value: bi("0x80000000000000000000"),
        p_bits: Some(127),
    });
    let rep = audit(&[ConcreteTarget::RsaKey(key)]);
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-COPPERSMITH"),
        "witnesses={:?} checks={:?}",
        rep.witnesses,
        rep.targets[0].checks
    );
}

#[test]
fn dlog_bsgs_and_pohlig_hellman_prime_power() {
    let p = bi("1019");
    let g = bi("2");
    let h = g.modpow(&BigInt::from(13u32), &p);
    let rep = audit(&[ConcreteTarget::DiscreteLog(DiscreteLogTarget {
        label: None,
        g: g.clone(),
        h: h.clone(),
        p: p.clone(),
        order: None,
        order_bound: Some(1019),
    })]);
    let w = rep.witnesses.iter().find(|w| w.attack_id == "BRK-DLP-SMALL").unwrap();
    assert!(w.recovered_secret.as_deref().unwrap().contains("d"));

    // p = 97 => p-1 = 96 = 2^5 * 3; g = 5 is primitive; h = g^37.
    let p2 = bi("97");
    let g2 = bi("5");
    let h2 = g2.modpow(&BigInt::from(37u32), &p2);
    let rep2 = audit(&[ConcreteTarget::DiscreteLog(DiscreteLogTarget {
        label: Some("ph".to_string()),
        g: g2,
        h: h2,
        p: p2,
        order: None,
        order_bound: None,
    })]);
    let w2 = rep2
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-DLP-SMALL")
        .unwrap_or_else(|| panic!("expected PH witness; checks={:?}", rep2.targets[0].checks));
    assert!(w2.recovered_secret.as_deref().unwrap().ends_with("25"), "{:?}", w2.recovered_secret);
}

#[test]
fn ecdsa_nonce_reuse_without_leak_hint() {
    let q = bi("2147483659"); // prime
    let d = bi("123456789");
    let k = bi("987654321");
    let r = bi("555555551");
    let z1 = bi("11111111");
    let z2 = bi("22222222");
    let s1 = (mod_inv(&k, &q).unwrap()
        * (z1.clone() + &r * &d))
        % &q;
    let s2 = (mod_inv(&k, &q).unwrap()
        * (z2.clone() + &r * &d))
        % &q;
    let rep = audit(&[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: None,
        curve_order_q: q,
        samples: vec![
            EcdsaSample { r: r.clone(), s: s1, z: z1, leaked_value: None },
            EcdsaSample { r, s: s2, z: z2, leaked_value: None },
        ],
        leaked_msb_bits: None,
        leaked_lsb_bits: None,
        public_key: None,
        bkz_block_size: None,
    })]);
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-ECDSA-HNP"),
        "checks={:?}",
        rep.targets[0].checks
    );
}

fn make_hnp_samples(q: &BigInt, leak_bits: usize, lsb: bool) -> (Vec<EcdsaSample>, BigInt) {
    use num_traits::Zero;
    let q_bits = q.bits() as usize;
    let d = bi("1342177279") % q;
    let mut samples = Vec::new();
    let mut seed = 0x1234_5678u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed
    };
    for _ in 0..10 {
        let r = BigInt::from(next()) % q;
        let k = if lsb {
            let a = BigInt::from(next() % 512);
            let high = BigInt::from(next() % 2048);
            (high << 10usize) | &a
        } else {
            // top leak_bits zero
            BigInt::from(next() % 2048)
        };
        let z = BigInt::from(next()) % q;
        let Some(k_inv) = mod_inv(&k, q) else { continue };
        let s = (&k_inv * (&z + &r * &d)) % q;
        let leaked = if lsb {
            Some(&k & &BigInt::from(1023))
        } else {
            Some(&k >> (q_bits - leak_bits))
        };
        let _ = k.is_zero();
        samples.push(EcdsaSample { r, s, z, leaked_value: leaked });
    }
    (samples, d)
}

#[test]
fn ecdsa_hnp_msb_and_lsb_leaks_recover_secret() {
    let q = bi("2147483659");
    let (samples, d) = make_hnp_samples(&q, 10, false);
    let rep = audit(&[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("msb".to_string()),
        curve_order_q: q.clone(),
        samples,
        leaked_msb_bits: Some(10),
        leaked_lsb_bits: None,
        public_key: None,
        bkz_block_size: None,
    })]);
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-ECDSA-HNP"),
        "MSB checks={:?}",
        rep.targets[0].checks
    );

    let (samples2, d2) = make_hnp_samples(&q, 10, true);
    let rep2 = audit(&[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("lsb".to_string()),
        curve_order_q: q.clone(),
        samples: samples2,
        leaked_msb_bits: None,
        leaked_lsb_bits: Some(10),
        public_key: None,
        bkz_block_size: None,
    })]);
    assert!(
        rep2.witnesses.iter().any(|w| w.attack_id == "BRK-ECDSA-HNP"),
        "LSB checks={:?} (d={d} d2={d2})",
        rep2.targets[0].checks
    );
}

#[test]
fn small_lwe_secret_recovered_and_verified() {
    use num_traits::Zero;
    let q = bi("97");
    let n = 4usize;
    let m = 8usize;
    let secret: Vec<BigInt> = vec![bi("1"), bi("-2"), bi("2"), bi("-1")];
    let mut seed = 0xDEADBEEFu64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 33) as i64
    };
    let mut a = Vec::new();
    let mut b = Vec::new();
    for _ in 0..m {
        let row: Vec<BigInt> = (0..n).map(|_| BigInt::from(next().rem_euclid(97))).collect();
        let mut acc = BigInt::zero();
        for (aij, sj) in row.iter().zip(&secret) {
            acc += aij * sj;
        }
        let e = BigInt::from((next() % 3) - 1);
        let bi_val = ((acc + e) % &q + &q) % &q;
        a.push(row);
        b.push(bi_val);
    }
    let rep = audit(&[ConcreteTarget::SmallLwe(SmallLweTarget {
        label: None,
        a,
        b,
        q: q.clone(),
        error_bound: Some(bi("1")),
        secret_bound: Some(bi("2")),
        block_size: Some(10),
    })]);
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-LWE-LATTICE"),
        "checks={:?}",
        rep.targets[0].checks
    );
}

#[test]
fn sbox_weak_and_aes_strong() {
    let weak = (0u8..16).collect::<Vec<_>>();
    let rep = audit(&[ConcreteTarget::CustomSBox(CustomSBoxTarget {
        label: None,
        name: "identity4".to_string(),
        table: weak,
        rounds: None,
        branch_number: None,
    })]);
    assert!(rep.diagnostics.iter().any(|d| d.code == "W_SYM_WEAK_SBOX"));
    let aes = proofoven_cryptanalysis::symmetric_trails::AES_SBOX.to_vec();
    let rep2 = audit(&[ConcreteTarget::CustomSBox(CustomSBoxTarget {
        label: None,
        name: "AES".to_string(),
        table: aes,
        rounds: None,
        branch_number: None,
    })]);
    assert!(rep2.diagnostics.is_empty(), "{:?}", rep2.targets[0].checks);
}

#[test]
fn json_params_and_key_selection_policy() {
    let raw = r#"{
      "targets": [
        {"kind":"rsa_key","label":"weak","n":"0x161c5","e":"0x4649"},
        {"kind":"discrete_log","label":"good_dlog","g":"0x2","h":"0x2","p":"0x3fb"}
      ]
    }"#;
    let mut targets = parse_targets_json(raw).unwrap();
    assert_eq!(targets.len(), 2);
    let mut params = BTreeMap::new();
    params.insert("order_bound".to_string(), "1019".to_string());
    apply_target_params(&mut targets[1], &params).unwrap();

    let candidates = vec![
        KeyCandidate { id: "weak".to_string(), target: targets[0].clone() },
        KeyCandidate { id: "good".to_string(), target: ConcreteTarget::RsaKey(RsaKeyTarget::public(
            (BigInt::from(1) << 2047usize) + bi("12345"),
            bi("65537"),
        )) },
    ];
    let mut budget = AttackBudget::default();
    let (_, sel) = select_key(&candidates, &SelectionPolicy::default(), &mut budget);
    assert_eq!(sel.selected.as_deref(), Some("good"));
    assert!(sel.rejected.iter().any(|r| r.id == "weak"));
}

#[test]
fn rsa_crt_standalone_factor_and_d_only_probes_are_honest() {
    let p = bi("10007");
    let q = bi("10009");
    let n = &p * &q;

    // A standalone p that does not divide n is inconsistent, not skipped.
    let mut bad_p = RsaKeyTarget::public(n.clone(), bi("65537"));
    bad_p.p = Some(bi("10037"));
    let rep = audit(&[ConcreteTarget::RsaKey(bad_p)]);
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"),
        "witnesses={:?}",
        rep.witnesses
    );

    // Valid and invalid d-only material are probed via e*d decryption round-trips.
    let e = bi("17");
    let phi = (&p - BigInt::from(1)) * (&q - BigInt::from(1));
    let d = mod_inv(&e, &phi).unwrap();
    let mut good = RsaKeyTarget::public(n.clone(), e.clone());
    good.d = Some(d.clone());
    let rep = audit(&[ConcreteTarget::RsaKey(good)]);
    assert!(!rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));
    assert!(rep.targets[0].checks.iter().any(|c| c.name == "RSA CRT key consistency"
        && matches!(c.status, CheckStatus::Passed)));

    let mut bad_d = RsaKeyTarget::public(n.clone(), e);
    bad_d.d = Some(&d + BigInt::from(1));
    let rep = audit(&[ConcreteTarget::RsaKey(bad_d)]);
    assert!(rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-CRT"));

    // Public p/q only: CRT scope must not claim unperformed private probes.
    let mut pq_only = RsaKeyTarget::public(n, bi("65537"));
    pq_only.p = Some(p);
    pq_only.q = Some(q);
    let rep = audit(&[ConcreteTarget::RsaKey(pq_only)]);
    let searched = rep.targets[0].horizon.searched_attacks.join(" | ");
    assert!(searched.contains("p*q=n, probable primality"), "{searched}");
    assert!(!searched.contains("CRT decryption probes"), "{searched}");
}

#[test]
fn rsa_budget_exhaustion_horizon_lists_only_skips() {
    let p = bi("1000003");
    let q = bi("1500007");
    let n = &p * &q;
    let mut budget = AttackBudget {
        max_ops: 0,
        used_ops: 0,
        max_lattice_dim: 48,
    };
    let rep = audit_targets(
        &[ConcreteTarget::RsaKey(RsaKeyTarget::public(n, bi("65537")))],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep.witnesses.is_empty());
    let searched = rep.targets[0].horizon.searched_attacks.join(" | ");
    assert!(!searched.contains("trial division"), "{searched}");
    assert!(!searched.contains("Fermat"), "{searched}");
    assert!(!searched.contains("Wiener"), "{searched}");
    assert!(rep.targets[0].horizon.horizon_bounds.contains("trial division <= 200000 skipped"));
    assert!(rep.targets[0].horizon.horizon_bounds.contains("Fermat close-prime"));
    assert!(rep.targets[0]
        .checks
        .iter()
        .any(|c| matches!(&c.status, CheckStatus::Skipped { reason } if reason.contains("budget exhausted"))));
}

#[test]
fn rsa_broadcast_pairwise_gcd_runs_below_e_threshold() {
    let p = bi("10007");
    let q1 = bi("10009");
    let q2 = bi("10037");
    let pairs = vec![
        RsaCongruence { c: bi("4"), n: &p * &q1 },
        RsaCongruence { c: bi("4"), n: &p * &q2 },
    ];
    let rep = audit(&[ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("short".to_string()),
        e: 5,
        pairs,
    })]);
    assert!(
        rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-GCD"),
        "witnesses={:?}",
        rep.witnesses
    );
    assert!(!rep.witnesses.iter().any(|w| w.attack_id == "BRK-RSA-HASTAD"));
}

#[test]
fn rsa_broadcast_skipped_hastad_horizon_is_honest() {
    let pairs = vec![
        RsaCongruence { c: bi("8"), n: bi("10007") },
        RsaCongruence { c: bi("8"), n: bi("10009") },
    ];
    let rep = audit(&[ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label: Some("few".to_string()),
        e: 3,
        pairs,
    })]);
    let searched = rep.targets[0].horizon.searched_attacks.join(" | ");
    assert!(searched.contains("pairwise GCD"), "{searched}");
    assert!(!searched.contains("Håstad"), "{searched}");
    assert!(rep.targets[0]
        .checks
        .iter()
        .any(|c| matches!(&c.status, CheckStatus::Skipped { reason } if reason.contains("need >= 3 pairs"))));
}

#[test]
fn dlog_explicit_order_factors_order_directly_when_p_minus_one_incomplete() {
    // p-1 = 2^5 * 3 * 19 * 1000003 * 1000033: both large factors exceed the
    // trial-division cap, so p-1 factorization is incomplete.
    let p = bi("1824065664180577");
    let g = bi("645325642271973"); // exact order 96 mod p
    let h = g.modpow(&BigInt::from(37u32), &p);
    let mut policy = AuditPolicy::default();
    policy.max_dlog_order_bits = 1; // force Pohlig-Hellman instead of BSGS
    let mut budget = AttackBudget::default();
    let rep = audit_targets(
        &[ConcreteTarget::DiscreteLog(DiscreteLogTarget {
            label: Some("explicit".to_string()),
            g,
            h,
            p,
            order: Some(bi("96")),
            order_bound: None,
        })],
        &policy,
        &mut budget,
    );
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-DLP-SMALL")
        .unwrap_or_else(|| panic!("checks={:?}", rep.targets[0].checks));
    assert!(w.recovered_secret.as_deref().unwrap().ends_with("25"));
    let searched = rep.targets[0].horizon.searched_attacks.join(" | ");
    assert!(searched.contains("explicit group order"), "{searched}");
    assert!(rep.targets[0].horizon.horizon_bounds.contains("factored explicit order"));
}

#[test]
fn ecdsa_hnp_invalid_leak_value_and_budget_are_gated() {
    let q = bi("2147483659");
    let (samples, _) = make_hnp_samples(&q, 10, true);
    let mut bad_samples = samples.clone();
    bad_samples[0].leaked_value = Some(bi("4096")); // out of range for 10-bit LSB leak
    let rep = audit(&[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
        label: Some("bad_leak".to_string()),
        curve_order_q: q.clone(),
        samples: bad_samples,
        leaked_msb_bits: None,
        leaked_lsb_bits: Some(10),
        public_key: None,
        bkz_block_size: Some(30),
    })]);
    assert!(rep.witnesses.is_empty());
    assert!(rep.targets[0]
        .checks
        .iter()
        .any(|c| matches!(&c.status, CheckStatus::Skipped { reason } if reason.contains("outside 10-bit leak range"))));
    assert!(rep.targets[0].horizon.horizon_bounds.contains("leaked_value=0x1000"));

    let mut budget = AttackBudget {
        max_ops: 0,
        used_ops: 0,
        max_lattice_dim: 48,
    };
    let rep = audit_targets(
        &[ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
            label: Some("zero_budget".to_string()),
            curve_order_q: q,
            samples,
            leaked_msb_bits: Some(10),
            leaked_lsb_bits: None,
            public_key: None,
            bkz_block_size: None,
        })],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep.witnesses.is_empty());
    assert!(!rep.targets[0].horizon.searched_attacks.iter().any(|s| s.contains("nonce reuse")));
    assert!(rep.targets[0].horizon.horizon_bounds.contains("nonce-reuse check skipped"));
}

#[test]
fn small_lwe_budget_is_charged_before_reduction() {
    use num_traits::Zero;
    let q = bi("97");
    let n = 4usize;
    let m = 8usize;
    let secret: Vec<BigInt> = vec![bi("1"), bi("-2"), bi("2"), bi("-1")];
    let mut seed = 0xDEADBEEFu64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 33) as i64
    };
    let mut a = Vec::new();
    let mut b = Vec::new();
    for _ in 0..m {
        let row: Vec<BigInt> = (0..n).map(|_| BigInt::from(next().rem_euclid(97))).collect();
        let mut acc = BigInt::zero();
        for (aij, sj) in row.iter().zip(&secret) {
            acc += aij * sj;
        }
        let e = BigInt::from((next() % 3) - 1);
        let bi_val = ((acc + e) % &q + &q) % &q;
        a.push(row);
        b.push(bi_val);
    }
    let mut budget = AttackBudget {
        max_ops: 1,
        used_ops: 0,
        max_lattice_dim: 48,
    };
    let rep = audit_targets(
        &[ConcreteTarget::SmallLwe(SmallLweTarget {
            label: Some("budget".to_string()),
            a,
            b,
            q,
            error_bound: Some(bi("1")),
            secret_bound: Some(bi("2")),
            block_size: Some(30),
        })],
        &AuditPolicy::default(),
        &mut budget,
    );
    assert!(rep.witnesses.is_empty());
    assert!(rep.targets[0].horizon.searched_attacks.is_empty());
    assert!(rep.targets[0].horizon.horizon_bounds.contains("skipped: budget exhausted"));
    assert!(rep.targets[0].horizon.horizon_bounds.contains("requested block_size=30"));
}

#[test]
fn params_multi_rejects_ambiguous_and_alias_conflicts() {
    let raw = r#"[
      {"kind":"rsa_key","label":"a","n":"0x161c5","e":"0x4649"},
      {"kind":"rsa_key","label":"b","n":"0x161c5","e":"0x4649"}
    ]"#;
    let mut targets = parse_targets_json(raw).unwrap();
    let mut params = BTreeMap::new();
    params.insert("n".to_string(), "0x12345".to_string());
    let err = proofoven_cryptanalysis::targeted_oven::apply_params_multi(&mut targets, &params)
        .unwrap_err();
    assert!(err.contains("ambiguous --param"), "{err}");

    let raw = r#"[{"kind":"ecdsa_hnp","curve_order_q":"0x7","samples":[]}]"#;
    let mut targets = parse_targets_json(raw).unwrap();
    let mut params = BTreeMap::new();
    params.insert("q".to_string(), "0x7".to_string());
    params.insert("curve_order_q".to_string(), "0x7".to_string());
    let err = apply_target_params(&mut targets[0], &params).unwrap_err();
    assert!(err.contains("ambiguous parameters"), "{err}");
}

#[test]
fn inferred_rsa_map_parses_partial_prime_hints() {
    use proofoven_eval::Value;
    let mut hint = BTreeMap::new();
    hint.insert("bits".to_string(), Value::Int(80));
    hint.insert(
        "value".to_string(),
        Value::Str("0x80000000000000000000".to_string()),
    );
    hint.insert("p_bits".to_string(), Value::Int(127));
    let mut map = BTreeMap::new();
    map.insert("n".to_string(), Value::Str("0x161c5".to_string()));
    map.insert("e".to_string(), Value::Str("0x4649".to_string()));
    map.insert("partial_p_msb".to_string(), Value::Map(hint));
    let target = proofoven_cryptanalysis::targeted_oven::target_from_value(&Value::Map(map))
        .expect("inferred RSA target");
    match target {
        ConcreteTarget::RsaKey(k) => {
            let h = k.partial_p_msb.expect("partial_p_msb parsed");
            assert_eq!(h.bits, 80);
            assert_eq!(h.value, bi("0x80000000000000000000"));
            assert_eq!(h.p_bits, Some(127));
        }
        other => panic!("unexpected target: {other:?}"),
    }
}

#[test]
fn cross_target_batch_gcd_is_budget_charged_and_honest() {
    let p = bi("1000003");
    let q1 = bi("2000003");
    let q2 = bi("3000017");
    let targets = [
        ConcreteTarget::RsaKey(RsaKeyTarget {
            label: Some("a".to_string()),
            ..RsaKeyTarget::public(&p * &q1, bi("65537"))
        }),
        ConcreteTarget::RsaKey(RsaKeyTarget {
            label: Some("b".to_string()),
            ..RsaKeyTarget::public(&p * &q2, bi("65537"))
        }),
    ];
    let mut budget = AttackBudget {
        max_ops: 0,
        used_ops: 0,
        max_lattice_dim: 48,
    };
    let rep = audit_targets(&targets, &AuditPolicy::default(), &mut budget);
    assert!(rep.witnesses.is_empty());
    assert!(rep.targets.iter().all(|t| {
        t.checks.iter().any(|c| {
            c.name == "RSA cross-target batch-GCD"
                && matches!(&c.status, CheckStatus::Skipped { reason } if reason.contains("budget exhausted"))
        })
    }));
    assert!(rep.targets.iter().all(|t| {
        t.horizon
            .horizon_bounds
            .contains("RSA cross-target batch-GCD skipped: budget exhausted")
    }));
    assert!(rep.horizon.searched_attacks.iter().all(|s| !s.contains("cross-target batch-GCD")));
}

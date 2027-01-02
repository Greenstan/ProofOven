use std::collections::BTreeSet;
use std::time::Instant;

use proofoven_ir::{
    all_primitives, curated_combinators, expand_cap_closure, lookup_primitive, lower_and_check,
    resolve_primitive, resolve_program_stubs, CapTag, PrimitiveKind, PrimitiveStatus,
    ResolveOptions, ResolveOutcome, ResolveQuery, ThreatLevel, ViewTrait, CAP_IMPLICATION_EDGES,
};
use proofoven_syntax::parse;

// ---------------------------------------------------------------------------
// 1. Registry Invariants (PQ_SAFE consistency, DAG lattice, runtime_backed)
// ---------------------------------------------------------------------------

#[test]
fn test_registry_pq_safe_consistency_and_unique_names() {
    let prims = all_primitives();
    assert!(prims.len() >= 60, "expected >= 60 registered primitives, got {}", prims.len());

    let mut seen_names = BTreeSet::new();
    for p in prims {
        assert!(
            seen_names.insert(p.name),
            "duplicate primitive name in STDLIB_PRIMITIVES: {}",
            p.name
        );
        let closed = expand_cap_closure(p.caps);
        if p.status == PrimitiveStatus::Recommended {
            if p.quantum_bits_num >= 64 {
                assert!(
                    closed.contains(&CapTag::PqSafe),
                    "Recommended primitive {} has quantum_bits_num={} >= 64 but lacks PQ_SAFE",
                    p.name,
                    p.quantum_bits_num
                );
                assert!(
                    !closed.contains(&CapTag::QuantumBroken),
                    "Recommended primitive {} has quantum_bits_num={} >= 64 but is marked QUANTUM_BROKEN",
                    p.name,
                    p.quantum_bits_num
                );
            } else if p.quantum_bits_num == 0 {
                assert!(
                    closed.contains(&CapTag::QuantumBroken),
                    "Recommended primitive {} has quantum_bits_num=0 but lacks QUANTUM_BROKEN",
                    p.name
                );
                assert!(
                    !closed.contains(&CapTag::PqSafe),
                    "Recommended primitive {} has quantum_bits_num=0 but claims PQ_SAFE",
                    p.name
                );
            }
            if closed.contains(&CapTag::ConstantTime) {
                assert!(
                    p.constant_time,
                    "primitive {} has CapTag::ConstantTime but constant_time=false",
                    p.name
                );
            }
            assert!(
                (1..=5).contains(&p.perf_tier),
                "primitive {} has out-of-range perf_tier {}",
                p.name,
                p.perf_tier
            );
        }
    }
}

#[test]
fn test_implication_lattice_strictly_unidirectional_acyclic() {
    for &(stronger, weaker) in CAP_IMPLICATION_EDGES {
        let from_stronger = expand_cap_closure(&[stronger]);
        let from_weaker = expand_cap_closure(&[weaker]);
        assert!(
            from_stronger.contains(&weaker),
            "{:?} must imply {:?}",
            stronger,
            weaker
        );
        assert!(
            !from_weaker.contains(&stronger),
            "implication {:?} => {:?} must be strictly unidirectional (cycle detected!)",
            stronger,
            weaker
        );
    }

    // Key semantic implications explicitly verified
    let aead = expand_cap_closure(&[CapTag::Aead]);
    assert!(aead.contains(&CapTag::IndCca2));
    assert!(aead.contains(&CapTag::IndCca));
    assert!(aead.contains(&CapTag::IndCpa));
    assert!(aead.contains(&CapTag::IntCtxt));
    assert!(aead.contains(&CapTag::IntPtxt));
    assert!(!expand_cap_closure(&[CapTag::IndCpa]).contains(&CapTag::IndCca2));
    assert!(!expand_cap_closure(&[CapTag::IndCpa]).contains(&CapTag::Aead));
    assert!(expand_cap_closure(&[CapTag::KnowledgeSoundness]).contains(&CapTag::Soundness));
    assert!(!expand_cap_closure(&[CapTag::Soundness]).contains(&CapTag::KnowledgeSoundness));
    assert!(expand_cap_closure(&[CapTag::UnconditionalIt]).contains(&CapTag::PqSafe));
    assert!(!expand_cap_closure(&[CapTag::PqSafe]).contains(&CapTag::UnconditionalIt));
}

#[test]
fn test_runtime_backed_flags_match_live_proofoven_eval_stdlib() {
    let expected_live = [
        "AES_GCM",
        "ChaCha20_Poly1305",
        "Ascon",
        "SHA256",
        "SHA3_256",
        "BLAKE3",
        "HMAC_SHA256",
        "AES_CMAC",
        "MLKEM",
        "ElGamal",
        "Paillier",
        "GoldwasserMicali",
        "Rabin",
        "RSA_OAEP",
        "RSA_PSS",
        "P256",
        "P384",
        "Ristretto255",
        "BLS12_381",
        "Shamir",
        "SigmaBullets",
        "FROST",
        "AdaptorSig",
        "TraitorTracing",
        "BroadcastEnc",
        "IPFE",
        "ABE",
        "PuncturedPRF",
        "VDF",
        "TLP",
        "LatticeTLP",
        "PathORAM",
        "SPECK",
        "AES128",
        "ChaCha20",
        "Poseidon2",
        "AES_CTR",
        "AES_OFB",
        "AES_CFB",
        // std.legacy.*
        "CBC_MAC",
        "TripleDES",
        "AES_CBC_NoMAC",
        "MD5",
        "SHA1",
        "DES",
        "DoubleDES",
        "RC4",
        "AES_ECB",
        "TextbookRSA",
        "CRC32",
        // std.classical.*
        "Caesar",
        "Vigenere",
        "Affine",
        "Substitution",
        "Hill",
        "RailFence",
    ];
    for name in expected_live {
        let info = lookup_primitive(name).unwrap_or_else(|| panic!("{name} missing from registry"));
        assert!(
            info.runtime_backed,
            "{name} is exported in proofoven-eval stdlib and must have runtime_backed == true"
        );
    }

    let expected_metadata_only = [
        "SHA512",
        "SHA3_512",
        "Argon2id",
        "MLDSA",
        "Ed25519",
        "X25519",
        "HKDF",
        "Schnorr",
    ];
    for name in expected_metadata_only {
        let info = lookup_primitive(name).unwrap_or_else(|| panic!("{name} missing from registry"));
        assert!(
            !info.runtime_backed,
            "{name} is metadata-only and must have runtime_backed == false"
        );
    }

    // STD-29: `ChaCha20Poly1305` resolves via alias to canonical runtime-backed `ChaCha20_Poly1305`.
    let chacha_alias = lookup_primitive("ChaCha20Poly1305")
        .expect("ChaCha20Poly1305 alias must resolve to ChaCha20_Poly1305");
    assert_eq!(chacha_alias.name, "ChaCha20_Poly1305");
    assert!(chacha_alias.runtime_backed);

    // Curated combinator safety invariants
    let combos = curated_combinators();
    assert_eq!(combos.len(), 4);
    for c in combos {
        assert!(
            !c.name.to_ascii_lowercase().contains("mac-then-encrypt")
                && !c.name.to_ascii_lowercase().contains("mte"),
            "unsafe MAC-then-Encrypt recipe must NEVER exist: {}",
            c.name
        );
        for comp in c.components {
            let info = lookup_primitive(comp)
                .unwrap_or_else(|| panic!("combinator component {comp} missing"));
            assert!(info.runtime_backed, "combinator component {comp} should be runtime-backed");
        }
    }
}

// ---------------------------------------------------------------------------
// 2. 25+ Positive Domain Scenarios + Curated Combinator Recipes
// ---------------------------------------------------------------------------

#[test]
fn test_positive_domain_scenarios_25_plus() {
    // 1. Modern AEAD + IND_CCA2 + CONSTANT_TIME + stateless + public_nonce + forbid QUANTUM_BROKEN
    let q1 = ResolveQuery::new()
        .with_caps([CapTag::Aead, CapTag::IndCca2, CapTag::ConstantTime])
        .with_view(ViewTrait::Stateless)
        .with_view(ViewTrait::PublicNonce)
        .with_forbid(CapTag::QuantumBroken)
        .with_runtime_backed(true);
    let r1 = resolve_primitive(&q1);
    assert!(matches!(r1, ResolveOutcome::Resolved { .. }));
    assert_eq!(r1.candidates()[0].name, "ChaCha20_Poly1305");
    // SC-05: AES_GCM uses table-based GHASH and does not claim constant_time;
    // a constant-time AEAD query must not select it.
    assert!(!r1.candidate_names().contains("AES_GCM"));
    assert!(r1.candidate_names().contains("Ascon"));
    let q1b = ResolveQuery::new()
        .with_caps([CapTag::Aead, CapTag::IndCca2])
        .with_view(ViewTrait::Stateless)
        .with_view(ViewTrait::PublicNonce)
        .with_forbid(CapTag::QuantumBroken)
        .with_runtime_backed(true);
    let r1b = resolve_primitive(&q1b);
    assert!(r1b.candidate_names().contains("AES_GCM"));

    // 2. Runtime-backed AEAD with 128-bit quantum security -> uniquely ChaCha20_Poly1305
    let q2 = ResolveQuery::new()
        .with_cap(CapTag::Aead)
        .with_min_quantum_bits(128)
        .with_runtime_backed(true);
    let r2 = resolve_primitive(&q2);
    assert_eq!(
        r2.candidates().iter().map(|c| c.name.as_str()).collect::<Vec<_>>(),
        vec!["ChaCha20_Poly1305"]
    );

    // 3. Lightweight standardized AEAD -> Ascon
    let q3 = ResolveQuery::new()
        .with_caps([CapTag::Aead, CapTag::Lightweight, CapTag::Standardized]);
    assert_eq!(resolve_primitive(&q3).candidates()[0].name, "Ascon");

    // 4. Hardware-accelerated AEAD -> AES_GCM
    let q4 = ResolveQuery::new().with_caps([CapTag::Aead, CapTag::HardwareAccelerated]);
    assert_eq!(resolve_primitive(&q4).candidates()[0].name, "AES_GCM");

    // 5. Length-extension immune collision-resistant runtime-backed hash -> BLAKE3 ranked #1
    let q5 = ResolveQuery::new()
        .with_kind(PrimitiveKind::Hash)
        .with_caps([CapTag::CollisionResistant, CapTag::LengthExtensionImmune])
        .with_runtime_backed(true);
    let r5 = resolve_primitive(&q5);
    assert_eq!(r5.candidates()[0].name, "BLAKE3");
    assert!(r5.candidate_names().contains("SHA3_256"));
    assert!(r5.candidate_names().contains("Poseidon2"));
    assert!(!r5.candidate_names().contains("SHA256"));

    // 6. ZK-friendly algebraic hash -> Poseidon2
    let q6 = ResolveQuery::new().with_caps([CapTag::CollisionResistant, CapTag::ZkFriendly]);
    assert_eq!(resolve_primitive(&q6).candidates()[0].name, "Poseidon2");

    // 7. 256-bit collision-resistant hash -> SHA512 / SHA3_512
    let q7 = ResolveQuery::new()
        .with_kind(PrimitiveKind::Hash)
        .with_cap(CapTag::CollisionResistant)
        .with_min_classical_bits(256);
    let n7 = resolve_primitive(&q7).candidate_names();
    assert!(n7.contains("SHA512") && n7.contains("SHA3_512"));

    // 8. XOF + PRF + KDF hash -> BLAKE3
    let q8 = ResolveQuery::new().with_caps([CapTag::Xof, CapTag::Prf, CapTag::Kdf]);
    assert_eq!(resolve_primitive(&q8).candidates()[0].name, "BLAKE3");

    // 9. Variable-length safe SUF-CMA MAC with 128-bit quantum security -> HMAC_SHA256
    let q9 = ResolveQuery::new()
        .with_caps([CapTag::Mac, CapTag::SuCma, CapTag::VarLenSafe])
        .with_min_quantum_bits(128);
    assert_eq!(resolve_primitive(&q9).candidates()[0].name, "HMAC_SHA256");

    // 10. Hardware-accelerated block-cipher MAC -> AES_CMAC
    let q10 = ResolveQuery::new().with_caps([CapTag::Mac, CapTag::HardwareAccelerated]);
    assert_eq!(resolve_primitive(&q10).candidates()[0].name, "AES_CMAC");

    // 11. Post-quantum IND-CCA2 KEM under QPT threat -> MLKEM
    let q11 = ResolveQuery::new()
        .with_caps([CapTag::Kem, CapTag::IndCca2])
        .with_threat(ThreatLevel::Qpt)
        .with_min_classical_bits(128)
        .with_min_quantum_bits(128);
    assert_eq!(resolve_primitive(&q11).candidates()[0].name, "MLKEM");

    // 12. Post-quantum digital signature under QPT threat -> MLDSA
    let q12 = ResolveQuery::new()
        .with_caps([CapTag::DigitalSignature, CapTag::EufCma])
        .with_threat(ThreatLevel::Qpt);
    assert_eq!(resolve_primitive(&q12).candidates()[0].name, "MLDSA");

    // 13. Classical standardized digital signature (runtime-backed) -> RSA_PSS (plus FROST)
    let q13 = ResolveQuery::new()
        .with_caps([CapTag::DigitalSignature, CapTag::Standardized])
        .with_runtime_backed(true);
    assert!(resolve_primitive(&q13).candidate_names().contains("RSA_PSS"));

    // 14. Threshold signature -> FROST
    let q14 = ResolveQuery::new().with_caps([CapTag::Threshold, CapTag::EufCma]);
    assert_eq!(resolve_primitive(&q14).candidates()[0].name, "FROST");

    // 15. Adaptor signature -> AdaptorSig
    let q15 = ResolveQuery::new().with_cap(CapTag::Adaptor);
    assert_eq!(resolve_primitive(&q15).candidates()[0].name, "AdaptorSig");

    // 16. Prime-order elliptic curve group -> Ristretto255 ranked #1 (1 assumption)
    let q16 = ResolveQuery::new()
        .with_cap(CapTag::PrimeOrderGroup)
        .with_runtime_backed(true);
    let r16 = resolve_primitive(&q16);
    assert_eq!(r16.candidates()[0].name, "Ristretto255");
    assert!(r16.candidate_names().contains("P256"));
    assert!(r16.candidate_names().contains("BLS12_381"));

    // 17. Pairing-friendly curve -> BLS12_381
    let q17 = ResolveQuery::new().with_cap(CapTag::PairingFriendly);
    assert_eq!(resolve_primitive(&q17).candidates()[0].name, "BLS12_381");

    // 18. Additively homomorphic PKE -> Paillier
    let q18 = ResolveQuery::new().with_caps([CapTag::Pke, CapTag::AdditiveHomomorphic]);
    assert_eq!(resolve_primitive(&q18).candidates()[0].name, "Paillier");

    // 19. Multiplicatively homomorphic PKE -> ElGamal
    let q19 = ResolveQuery::new().with_caps([CapTag::Pke, CapTag::MultiplicativeHomomorphic]);
    assert_eq!(resolve_primitive(&q19).candidates()[0].name, "ElGamal");

    // 20. XOR-homomorphic PKE -> GoldwasserMicali
    let q20 = ResolveQuery::new().with_caps([CapTag::Pke, CapTag::XorHomomorphic]);
    assert_eq!(resolve_primitive(&q20).candidates()[0].name, "GoldwasserMicali");

    // 21. Classical IND-CCA2 PKE -> RSA_OAEP
    let q21 = ResolveQuery::new().with_caps([CapTag::Pke, CapTag::IndCca2]);
    assert_eq!(resolve_primitive(&q21).candidates()[0].name, "RSA_OAEP");

    // 22. Trapdoor permutation -> Rabin
    let q22 = ResolveQuery::new().with_cap(CapTag::TrapdoorPermutation);
    assert_eq!(resolve_primitive(&q22).candidates()[0].name, "Rabin");

    // 23. Unconditional information-theoretic secret sharing -> Shamir (0 assumptions!)
    let q23 = ResolveQuery::new()
        .with_cap(CapTag::SecretSharing)
        .with_threat(ThreatLevel::Unbounded);
    let r23 = resolve_primitive(&q23);
    assert_eq!(r23.candidates()[0].name, "Shamir");
    assert!(r23.candidates()[0].assumptions.is_empty());

    // 24. Transparent ZKP with Soundness (monotonic closure from KnowledgeSoundness!) -> SigmaBullets
    let q24 = ResolveQuery::new()
        .with_caps([CapTag::ZeroKnowledge, CapTag::Soundness, CapTag::Transparent]);
    assert_eq!(resolve_primitive(&q24).candidates()[0].name, "SigmaBullets");

    // 25. Memory-hard password KDF -> Argon2id
    let q25 = ResolveQuery::new().with_caps([CapTag::Kdf, CapTag::MemoryHard]);
    assert_eq!(resolve_primitive(&q25).candidates()[0].name, "Argon2id");

    // 26. Lightweight block cipher -> SPECK
    let q26 = ResolveQuery::new().with_caps([CapTag::Prp, CapTag::Lightweight]);
    assert_eq!(resolve_primitive(&q26).candidates()[0].name, "SPECK");

    // 27. Puncturable PRF -> PuncturedPRF
    let q27 = ResolveQuery::new().with_caps([CapTag::Puncturable, CapTag::Prf]);
    assert_eq!(resolve_primitive(&q27).candidates()[0].name, "PuncturedPRF");

    // 28. Stateful Oblivious RAM -> PathORAM
    let q28 = ResolveQuery::new()
        .with_cap(CapTag::ObliviousRam)
        .with_view(ViewTrait::Stateful);
    assert_eq!(resolve_primitive(&q28).candidates()[0].name, "PathORAM");

    // 29. Frontier primitives: VDF, TLP, IPFE, ABE, BroadcastEnc, TraitorTracing
    assert_eq!(
        resolve_primitive(&ResolveQuery::new().with_cap(CapTag::VerifiableDelay)).candidates()[0].name,
        "VDF"
    );
    assert_eq!(
        resolve_primitive(&ResolveQuery::new().with_cap(CapTag::TimeLock)).candidates()[0].name,
        "TLP"
    );
    assert_eq!(
        resolve_primitive(&ResolveQuery::new().with_cap(CapTag::FunctionalEncryption)).candidates()[0].name,
        "IPFE"
    );
    assert_eq!(
        resolve_primitive(&ResolveQuery::new().with_cap(CapTag::AttributeBased)).candidates()[0].name,
        "ABE"
    );
    assert_eq!(
        resolve_primitive(&ResolveQuery::new().with_cap(CapTag::TraitorTracing)).candidates()[0].name,
        "TraitorTracing"
    );
    let bcast = resolve_primitive(&ResolveQuery::new().with_cap(CapTag::Broadcast)).candidate_names();
    assert!(bcast.contains("BroadcastEnc") && bcast.contains("TraitorTracing"));

    // 30. Curated combinators resolved cleanly when enabled
    let q_etm = ResolveQuery::new()
        .with_caps([CapTag::Aead, CapTag::IntCtxt])
        .with_allow_combinators(true);
    let r_etm = resolve_primitive(&q_etm);
    assert!(r_etm
        .candidate_names()
        .contains("Encrypt-then-MAC(AES_CTR, HMAC_SHA256)"));
    // Single primitive with 1 assumption ranks ahead of 2-assumption combinator
    assert!(!r_etm.candidates()[0].is_combinator);

    let q_kem = ResolveQuery::new()
        .with_caps([CapTag::Kem, CapTag::IndCca2])
        .with_threat(ThreatLevel::Qpt)
        .with_allow_combinators(true);
    let n_kem = resolve_primitive(&q_kem).candidate_names();
    assert!(n_kem.contains("MLKEM"));
    assert!(n_kem.contains("HybridKEM(Ristretto255, MLKEM768)"));
    assert!(n_kem.contains("FO_KEM(MLKEM)"));

    let q_fs = ResolveQuery::new()
        .with_caps([CapTag::ZeroKnowledge, CapTag::KnowledgeSoundness])
        .with_view(ViewTrait::NonInteractive)
        .with_allow_combinators(true);
    assert!(resolve_primitive(&q_fs)
        .candidate_names()
        .contains("FiatShamir(SigmaBullets, SHA256)"));

    // JSON serialization round-trip for CLI & WASM bridge
    let json = serde_json::to_string(&r1).expect("ResolveOutcome must serialize to JSON");
    let decoded: ResolveOutcome =
        serde_json::from_str(&json).expect("ResolveOutcome must deserialize from JSON");
    assert_eq!(r1, decoded);
}

// ---------------------------------------------------------------------------
// 3. 15+ Negative Cases: Theoretical Impossibilities, LegacyOnly, Catalog-Gap MUS
// ---------------------------------------------------------------------------

#[test]
fn test_negative_impossibilities_legacy_only_and_exact_mus_15_plus() {
    // --- Theoretical Impossibilities (`E_RESOLVE_IMPOSSIBLE_SPEC`) ---
    let impossible_cases: Vec<(&str, ResolveQuery, &str)> = vec![
        (
            "1. DETERMINISTIC + IND_CPA",
            ResolveQuery::new().with_caps([CapTag::Deterministic, CapTag::IndCpa]),
            "Goldwasser-Micali",
        ),
        (
            "2. DETERMINISTIC + AEAD (via AEAD => IND_CPA)",
            ResolveQuery::new().with_caps([CapTag::Deterministic, CapTag::Aead]),
            "Goldwasser-Micali",
        ),
        (
            "3. PUBLIC_KEY + UNCONDITIONAL_IT",
            ResolveQuery::new().with_caps([CapTag::PublicKey, CapTag::UnconditionalIt]),
            "Public-Key",
        ),
        (
            "4. KEM + threat: Unbounded",
            ResolveQuery::new()
                .with_cap(CapTag::Kem)
                .with_threat(ThreatLevel::Unbounded),
            "Public-Key",
        ),
        (
            "5. PERFECT_SECRECY + KEY_SHORTER_THAN_MSG",
            ResolveQuery::new().with_caps([CapTag::PerfectSecrecy, CapTag::KeyShorterThanMsg]),
            "Shannon",
        ),
        (
            "6. TWO_TIME_PAD_SAFE + STREAM_OTP",
            ResolveQuery::new().with_caps([CapTag::TwoTimePadSafe, CapTag::StreamOtp]),
            "OTP",
        ),
        (
            "7. PUBLIC_VERIFIABLE_SIG + UNCONDITIONAL_IT",
            ResolveQuery::new().with_caps([CapTag::PublicVerifiableSig, CapTag::UnconditionalIt]),
            "Signature",
        ),
        (
            "8. DIGITAL_SIGNATURE + threat: Unbounded",
            ResolveQuery::new()
                .with_cap(CapTag::DigitalSignature)
                .with_threat(ThreatLevel::Unbounded),
            "Signature",
        ),
        (
            "9. Direct contradiction: AEAD required & forbidden",
            ResolveQuery::new()
                .with_cap(CapTag::Aead)
                .with_forbid(CapTag::Aead),
            "Contradiction",
        ),
        (
            "10. Transitive contradiction: AEAD required, IND_CPA forbidden",
            ResolveQuery::new()
                .with_cap(CapTag::Aead)
                .with_forbid(CapTag::IndCpa),
            "Contradiction",
        ),
        (
            "11. Transitive contradiction: KNOWLEDGE_SOUNDNESS required, SOUNDNESS forbidden",
            ResolveQuery::new()
                .with_cap(CapTag::KnowledgeSoundness)
                .with_forbid(CapTag::Soundness),
            "Contradiction",
        ),
        (
            "12. Quantum contradiction: QUANTUM_BROKEN + threat QPT",
            ResolveQuery::new()
                .with_cap(CapTag::QuantumBroken)
                .with_threat(ThreatLevel::Qpt),
            "Quantum",
        ),
        (
            "13. Operational view contradiction: stateless + stateful",
            ResolveQuery::new()
                .with_view(ViewTrait::Stateless)
                .with_view(ViewTrait::Stateful),
            "Interface",
        ),
    ];

    for (label, q, expected_ref) in impossible_cases {
        match resolve_primitive(&q) {
            ResolveOutcome::Impossible {
                code,
                theorem_ref,
                reason,
            } => {
                assert_eq!(code, "E_RESOLVE_IMPOSSIBLE_SPEC", "{label}");
                assert!(
                    theorem_ref.contains(expected_ref),
                    "{label}: expected theorem_ref containing '{expected_ref}', got '{theorem_ref}'"
                );
                assert!(!reason.is_empty(), "{label}");
            }
            other => panic!("{label}: expected Impossible, got {other:?}"),
        }
    }

    // --- Legacy-Only Cases (`E_RESOLVE_LEGACY_ONLY`) ---
    // 14. Checksum only exists in Broken (CRC32)
    let q_legacy_crc = ResolveQuery::new().with_kind(PrimitiveKind::Checksum);
    match resolve_primitive(&q_legacy_crc) {
        ResolveOutcome::LegacyOnly {
            code,
            legacy_candidates,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_LEGACY_ONLY");
            assert_eq!(legacy_candidates[0].name, "CRC32");
        }
        other => panic!("expected LegacyOnly(CRC32), got {other:?}"),
    }
    assert_eq!(
        resolve_primitive(&q_legacy_crc.with_allow_legacy(true)).candidates()[0].name,
        "CRC32"
    );

    // 15. ClassicalCipher only exists in Broken
    let q_legacy_classical = ResolveQuery::new().with_kind(PrimitiveKind::ClassicalCipher);
    match resolve_primitive(&q_legacy_classical) {
        ResolveOutcome::LegacyOnly {
            code,
            legacy_candidates,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_LEGACY_ONLY");
            assert!(legacy_candidates.iter().any(|c| c.name == "Caesar"));
        }
        other => panic!("expected LegacyOnly(ClassicalCipher), got {other:?}"),
    }

    // 16. Fixed-length-only MAC forbidding VAR_LEN_SAFE -> CBC_MAC only
    let q_legacy_cbcmac = ResolveQuery::new()
        .with_kind(PrimitiveKind::Mac)
        .with_view(ViewTrait::FixedLength)
        .with_forbid(CapTag::VarLenSafe);
    match resolve_primitive(&q_legacy_cbcmac) {
        ResolveOutcome::LegacyOnly {
            code,
            legacy_candidates,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_LEGACY_ONLY");
            assert_eq!(legacy_candidates[0].name, "CBC_MAC");
        }
        other => panic!("expected LegacyOnly(CBC_MAC), got {other:?}"),
    }

    // 17. Deterministic SymEncMode -> AES_ECB only
    let q_legacy_ecb = ResolveQuery::new()
        .with_kind(PrimitiveKind::SymEncMode)
        .with_cap(CapTag::Deterministic);
    match resolve_primitive(&q_legacy_ecb) {
        ResolveOutcome::LegacyOnly {
            code,
            legacy_candidates,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_LEGACY_ONLY");
            assert_eq!(legacy_candidates[0].name, "AES_ECB");
        }
        other => panic!("expected LegacyOnly(AES_ECB), got {other:?}"),
    }

    // --- Catalog-Gap MUS & Near-Miss Labeling (`E_RESOLVE_NO_MATCH`) ---
    // 18. Post-quantum pairing-friendly curve
    let q_pq_pair = ResolveQuery::new()
        .with_cap(CapTag::PairingFriendly)
        .with_threat(ThreatLevel::Qpt)
        .with_view(ViewTrait::Stateless); // redundant constraint that MUST be pruned from MUS!
    match resolve_primitive(&q_pq_pair) {
        ResolveOutcome::NoMatch {
            code,
            minimal_unsat_subset,
            rejected_near_misses,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_NO_MATCH");
            assert_eq!(
                minimal_unsat_subset,
                vec!["property(PAIRING_FRIENDLY)", "threat(QPT)"],
                "redundant view(stateless) must be pruned from exact MUS"
            );
            let bls = rejected_near_misses
                .iter()
                .find(|r| r.name == "BLS12_381")
                .expect("BLS12_381 must appear as near miss");
            assert_eq!(bls.failed_constraints, vec!["threat(QPT)"]);
        }
        other => panic!("expected NoMatch for PQ pairing, got {other:?}"),
    }

    // 19. Post-quantum runtime-backed constant-time digital signature (honest S17-A-11 flags!)
    let q_pq_rt_sig = ResolveQuery::new()
        .with_cap(CapTag::DigitalSignature)
        .with_threat(ThreatLevel::Qpt)
        .with_runtime_backed(true)
        .with_constant_time(true);
    match resolve_primitive(&q_pq_rt_sig) {
        ResolveOutcome::NoMatch {
            code,
            minimal_unsat_subset,
            rejected_near_misses,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_NO_MATCH");
            assert_eq!(
                minimal_unsat_subset,
                vec![
                    "property(DIGITAL_SIGNATURE)",
                    "constant_time == true"
                ]
            );
            let mldsa = rejected_near_misses
                .iter()
                .find(|r| r.name == "MLDSA")
                .expect("MLDSA must appear as near miss");
            assert!(
                mldsa.failed_constraints.contains(&"runtime_backed == true".to_string())
                    && mldsa.failed_constraints.contains(&"constant_time == true".to_string()),
                "MLDSA must honestly fail runtime_backed and unverified constant_time, got: {:?}",
                mldsa.failed_constraints
            );
        }
        other => panic!("expected NoMatch for runtime-backed PQ sig, got {other:?}"),
    }

    // 20. Post-quantum additively homomorphic encryption
    let q_pq_ahe = ResolveQuery::new()
        .with_cap(CapTag::AdditiveHomomorphic)
        .with_forbid(CapTag::QuantumBroken);
    match resolve_primitive(&q_pq_ahe) {
        ResolveOutcome::NoMatch {
            code,
            minimal_unsat_subset,
            rejected_near_misses,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_NO_MATCH");
            assert_eq!(
                minimal_unsat_subset,
                vec!["property(ADDITIVE_HOMOMORPHIC)", "forbid(QUANTUM_BROKEN)"]
            );
            let paillier = rejected_near_misses
                .iter()
                .find(|r| r.name == "Paillier")
                .expect("Paillier must appear as near miss");
            assert_eq!(paillier.failed_constraints, vec!["forbid(QUANTUM_BROKEN)"]);
        }
        other => panic!("expected NoMatch for PQ AHE, got {other:?}"),
    }

    // 21. Nonce-misuse-resistant AEAD (1-constraint MUS!)
    let q_nmr = ResolveQuery::new().with_caps([CapTag::Aead, CapTag::NonceMisuseResistant]);
    match resolve_primitive(&q_nmr) {
        ResolveOutcome::NoMatch {
            code,
            minimal_unsat_subset,
            rejected_near_misses,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_NO_MATCH");
            assert_eq!(minimal_unsat_subset, vec!["property(NONCE_MISUSE_RESISTANT)"]);
            assert!(rejected_near_misses
                .iter()
                .any(|r| r.name == "ChaCha20_Poly1305"
                    && r.failed_constraints == vec!["property(NONCE_MISUSE_RESISTANT)"]));
        }
        other => panic!("expected NoMatch for NMR AEAD, got {other:?}"),
    }

    // 22. Post-quantum transparent ZKP
    let q_pq_zkp = ResolveQuery::new()
        .with_caps([CapTag::ZeroKnowledge, CapTag::Transparent])
        .with_threat(ThreatLevel::Qpt);
    match resolve_primitive(&q_pq_zkp) {
        ResolveOutcome::NoMatch {
            code,
            rejected_near_misses,
            ..
        } => {
            assert_eq!(code, "E_RESOLVE_NO_MATCH");
            assert!(rejected_near_misses
                .iter()
                .any(|r| r.name == "SigmaBullets" && r.failed_constraints == vec!["threat(QPT)"]));
        }
        other => panic!("expected NoMatch for PQ transparent ZKP, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 4. End-to-End AST Program Stub Resolution & L3 Pinning Gate
// ---------------------------------------------------------------------------

#[test]
fn test_program_stub_resolution_and_l3_unpinned_gate() {
    let l1_src = r#"
level L1

stub Channel : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]
  view: [stateless, public_nonce]
  forbid: [QUANTUM_BROKEN]
  threat: QPT
  min_bits: classical 256, quantum 128
  law roundtrip(k, n, m, ad): dec(k, n, enc(k, n, m, ad), ad) == m

stub ClassicRO : Bits(*) -> Bits(256) as RandomOracle

stub BadDetEnc:
  properties: [DETERMINISTIC, IND_CPA]

theorem sponge_indiff
  threat: PPT in AGM(G)
  claim: Sponge indiff IdealRO using Sim
proof:
  by h_coeff (bad_events, ratio_eps) | loss: q^2 / 2^c
"#;
    let ast = parse(l1_src).expect("L1 program must parse cleanly");
    let compile = lower_and_check(ast.clone());
    assert!(
        !compile.diagnostics.iter().any(|d| d.code == "E_ADEQ_STATEFUL_COLLAPSE"),
        "indiff claim should not trigger stateless collapse"
    );

    let report = resolve_program_stubs(
        &ast,
        &ResolveOptions {
            require_runtime_backed: true,
            auto_resolve: true,
            ..Default::default()
        },
    );
    // ClassicRO has no constraints so only Channel and BadDetEnc are resolved
    assert_eq!(report.entries.len(), 2);
    assert_eq!(report.entries[0].stub_name, "Channel");
    assert_eq!(
        report.entries[0].outcome.candidates()[0].name,
        "ChaCha20_Poly1305"
    );
    assert_eq!(report.entries[0].query.laws.len(), 1);
    assert_eq!(report.entries[1].stub_name, "BadDetEnc");
    assert!(matches!(
        report.entries[1].outcome,
        ResolveOutcome::Impossible { ref code, .. } if code == "E_RESOLVE_IMPOSSIBLE_SPEC"
    ));
    assert!(report
        .diagnostics
        .iter()
        .any(|d| d.code == "E_RESOLVE_IMPOSSIBLE_SPEC"));

    // L3 strict + auto_resolve MUST emit E_L3_UNPINNED_AUTO_RESOLVE
    let l3_src = r#"
level L3

stub KemPrim:
  properties: [KEM, IND_CCA2]
  threat: QPT
  min_bits: classical 128, quantum 128
"#;
    let l3_ast = parse(l3_src).expect("L3 program must parse");
    let l3_report = resolve_program_stubs(
        &l3_ast,
        &ResolveOptions {
            strict: true,
            auto_resolve: true,
            ..Default::default()
        },
    );
    assert_eq!(l3_report.entries.len(), 1);
    assert_eq!(l3_report.entries[0].outcome.candidates()[0].name, "MLKEM");
    assert!(
        l3_report
            .diagnostics
            .iter()
            .any(|d| d.code == "E_L3_UNPINNED_AUTO_RESOLVE"),
        "L3 strict auto_resolve must emit E_L3_UNPINNED_AUTO_RESOLVE, got: {:?}",
        l3_report.diagnostics
    );

    // JSON round-trip of full ProgramResolveReport
    let json = serde_json::to_string(&l3_report).expect("ProgramResolveReport JSON");
    assert!(json.contains("E_L3_UNPINNED_AUTO_RESOLVE"));
    assert!(json.contains("MLKEM"));
}

// ---------------------------------------------------------------------------
// 5. Monotonicity Property Test (1,500 Random Queries) + < 1 ms Speed Test
// ---------------------------------------------------------------------------

struct XorShift64(u64);

impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn pick<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        &slice[(self.next() as usize) % slice.len()]
    }
}

#[test]
fn test_monotonicity_1500_random_queries_and_sub_millisecond_latency() {
    let caps = [
        CapTag::Aead,
        CapTag::IndCpa,
        CapTag::IndCca,
        CapTag::IndCca2,
        CapTag::IntCtxt,
        CapTag::CollisionResistant,
        CapTag::LengthExtensionImmune,
        CapTag::Prf,
        CapTag::Prp,
        CapTag::Mac,
        CapTag::EufCma,
        CapTag::SuCma,
        CapTag::VarLenSafe,
        CapTag::PublicKey,
        CapTag::Kem,
        CapTag::Pke,
        CapTag::DigitalSignature,
        CapTag::PrimeOrderGroup,
        CapTag::PairingFriendly,
        CapTag::ZeroKnowledge,
        CapTag::Soundness,
        CapTag::KnowledgeSoundness,
        CapTag::PqSafe,
        CapTag::QuantumBroken,
        CapTag::UnconditionalIt,
        CapTag::ConstantTime,
        CapTag::Standardized,
        CapTag::Lightweight,
    ];
    let views = [
        ViewTrait::Stateless,
        ViewTrait::Stateful,
        ViewTrait::PublicNonce,
        ViewTrait::AssociatedData,
        ViewTrait::DeterministicApi,
        ViewTrait::RandomizedApi,
        ViewTrait::Keyed,
        ViewTrait::Unkeyed,
        ViewTrait::VariableLength,
        ViewTrait::SoftwareConstantTime,
        ViewTrait::PubliclyVerifiable,
    ];
    let kinds = [
        PrimitiveKind::Aead,
        PrimitiveKind::BlockCipher,
        PrimitiveKind::Hash,
        PrimitiveKind::Mac,
        PrimitiveKind::Kem,
        PrimitiveKind::Pke,
        PrimitiveKind::Signature,
        PrimitiveKind::Group,
        PrimitiveKind::Zkp,
        PrimitiveKind::SecretSharing,
    ];
    let bit_thresholds: [u16; 4] = [64, 126, 128, 192];

    let mut rng = XorShift64(0x5EED_6600_C0DE_CAFE);
    let trials = 1_500usize;
    let mut non_empty_base_count = 0usize;

    let start = Instant::now();
    for trial in 0..trials {
        let mut base = ResolveQuery::new()
            .with_allow_combinators(trial % 2 == 0)
            .with_allow_legacy(trial % 7 == 0);

        if rng.next() % 3 == 0 {
            base = base.with_kind(*rng.pick(&kinds));
        }
        let n_caps = (rng.next() % 3) as usize;
        for _ in 0..n_caps {
            base = base.with_cap(*rng.pick(&caps));
        }
        if rng.next() % 3 == 0 {
            base = base.with_view(*rng.pick(&views));
        }
        if rng.next() % 4 == 0 {
            base = base.with_forbid(*rng.pick(&caps));
        }
        if rng.next() % 4 == 0 {
            base = base.with_threat(ThreatLevel::Ppt);
        }
        if rng.next() % 4 == 0 {
            base = base.with_min_classical_bits(*rng.pick(&bit_thresholds));
        }

        let res_base = resolve_primitive(&base);
        let set_base = res_base.candidate_names();
        if !set_base.is_empty() {
            non_empty_base_count += 1;
        }

        // Tighten `base` with one additional constraint
        let mut refined = base.clone();
        match rng.next() % 10 {
            0 => refined = refined.with_cap(*rng.pick(&caps)),
            1 => refined = refined.with_view(*rng.pick(&views)),
            2 => refined = refined.with_forbid(*rng.pick(&caps)),
            3 => {
                // Strictly escalate threat: None -> Ppt -> Qpt -> Unbounded
                refined.threat = Some(match refined.threat {
                    None => ThreatLevel::Ppt,
                    Some(ThreatLevel::Ppt) => ThreatLevel::Qpt,
                    Some(ThreatLevel::Qpt) | Some(ThreatLevel::Unbounded) => ThreatLevel::Unbounded,
                });
            }
            4 => {
                let cur = refined.min_classical_bits.unwrap_or(0);
                refined.min_classical_bits = Some(cur.max(*rng.pick(&bit_thresholds)));
            }
            5 => {
                let cur = refined.min_quantum_bits.unwrap_or(0);
                refined.min_quantum_bits = Some(cur.max(*rng.pick(&bit_thresholds)));
            }
            6 => refined.require_constant_time = true,
            7 => refined.require_runtime_backed = true,
            8 => {
                let cur = refined.max_assumptions.unwrap_or(4);
                refined.max_assumptions = Some(cur.min((rng.next() % 3) as usize));
            }
            _ => {
                if refined.kind.is_none() {
                    refined.kind = Some(*rng.pick(&kinds));
                } else {
                    refined = refined.with_cap(*rng.pick(&caps));
                }
            }
        }

        let res_refined = resolve_primitive(&refined);
        let set_refined = res_refined.candidate_names();

        assert!(
            set_refined.is_subset(&set_base),
            "MONOTONICITY VIOLATION at trial {trial}!\nbase={base:?}\nrefined={refined:?}\nbase_set={set_base:?}\nrefined_set={set_refined:?}"
        );
    }
    let elapsed = start.elapsed();
    let total_queries = (trials * 2) as f64;
    let avg_us = (elapsed.as_secs_f64() * 1_000_000.0) / total_queries;

    assert!(
        non_empty_base_count >= 250,
        "expected >= 250 non-empty base queries for strong monotonicity coverage, got {non_empty_base_count}"
    );
    assert!(
        avg_us < 1_000.0,
        "expected < 1 ms (1000 us) per resolution query, got avg {avg_us:.2} us"
    );

    // Single worst-case query latency check (< 1 ms)
    let q_complex = ResolveQuery::new()
        .with_caps([CapTag::Aead, CapTag::IndCca2, CapTag::ConstantTime])
        .with_view(ViewTrait::Stateless)
        .with_view(ViewTrait::PublicNonce)
        .with_forbid(CapTag::QuantumBroken)
        .with_threat(ThreatLevel::Qpt)
        .with_min_classical_bits(128)
        .with_min_quantum_bits(128)
        .with_allow_combinators(true);
    let t0 = Instant::now();
    let out = resolve_primitive(&q_complex);
    let single_us = t0.elapsed().as_secs_f64() * 1_000_000.0;
    assert!(matches!(out, ResolveOutcome::Resolved { .. }));
    assert!(
        single_us < 1_000.0,
        "single complex resolution took {single_us:.2} us (budget < 1000 us)"
    );
}

// ---------------------------------------------------------------------------
// 6. Phase 8 Self-Hosted `.oven` Stdlib Provenance Coverage (40 Layer-1 Primitives)
// ---------------------------------------------------------------------------

#[test]
fn test_certified_self_hosted_provenance_all_40_primitives() {
    use proofoven_ir::resolve::{certified_self_hosted_primitives, lookup_self_hosted_certified};

    let expected: &[(&str, &str, &str)] = &[
        // Existing 17
        ("HMAC_SHA256", "stdlib/hmac_sha256.oven", "hmac_sha256_prf_security"),
        ("AES_CTR", "stdlib/aes_modes.oven", "aes_modes_ind_cpa_security"),
        ("AES_OFB", "stdlib/aes_modes.oven", "aes_modes_ind_cpa_security"),
        ("AES_CFB", "stdlib/aes_modes.oven", "aes_modes_ind_cpa_security"),
        ("AES_CMAC", "stdlib/aes_modes.oven", "aes_modes_ind_cpa_security"),
        ("Shamir", "stdlib/shamir.oven", "shamir_perfect_privacy"),
        ("ElGamal", "stdlib/elgamal.oven", "elgamal_ind_cpa_ddh"),
        ("Rabin", "stdlib/rabin_gm_paillier.oven", "factoring_pke_security"),
        ("GoldwasserMicali", "stdlib/rabin_gm_paillier.oven", "factoring_pke_security"),
        ("Paillier", "stdlib/rabin_gm_paillier.oven", "factoring_pke_security"),
        ("RSA_OAEP", "stdlib/rsa_padding.oven", "rsa_oaep_pss_security"),
        ("RSA_PSS", "stdlib/rsa_padding.oven", "rsa_oaep_pss_security"),
        ("VDF", "stdlib/frontier_modes.oven", "frontier_modes_security"),
        ("TLP", "stdlib/frontier_modes.oven", "frontier_modes_security"),
        ("AdaptorSig", "stdlib/frontier_modes.oven", "frontier_modes_security"),
        ("BroadcastEnc", "stdlib/frontier_modes.oven", "frontier_modes_security"),
        ("TraitorTracing", "stdlib/frontier_modes.oven", "frontier_modes_security"),
        // Newly migrated 22
        ("FROST", "stdlib/frontier_advanced.oven", "frontier_advanced_security"),
        ("IPFE", "stdlib/frontier_advanced.oven", "frontier_advanced_security"),
        ("ABE", "stdlib/frontier_advanced.oven", "frontier_advanced_security"),
        ("PuncturedPRF", "stdlib/frontier_advanced.oven", "frontier_advanced_security"),
        ("iO", "stdlib/frontier_advanced.oven", "frontier_advanced_security"),
        ("PathORAM", "stdlib/frontier_advanced.oven", "frontier_advanced_security"),
        ("SigmaBullets", "stdlib/zk_and_helpers.oven", "zk_and_helpers_security"),
        ("merkle_root", "stdlib/zk_and_helpers.oven", "zk_and_helpers_security"),
        ("goldreich_levin_bit", "stdlib/zk_and_helpers.oven", "zk_and_helpers_security"),
        ("Caesar", "stdlib/classical.oven", "otp_perfect_secrecy"),
        ("Vigenere", "stdlib/classical.oven", "otp_perfect_secrecy"),
        ("Affine", "stdlib/classical.oven", "otp_perfect_secrecy"),
        ("Substitution", "stdlib/classical.oven", "otp_perfect_secrecy"),
        ("Hill", "stdlib/classical.oven", "otp_perfect_secrecy"),
        ("OTP", "stdlib/classical.oven", "otp_perfect_secrecy"),
        ("RailFence", "stdlib/classical.oven", "otp_perfect_secrecy"),
        ("DoubleDES", "stdlib/legacy_modes.oven", "cbc_mac_fixed_length_prf"),
        ("TripleDES", "stdlib/legacy_modes.oven", "cbc_mac_fixed_length_prf"),
        ("AES_ECB", "stdlib/legacy_modes.oven", "cbc_mac_fixed_length_prf"),
        ("AES_CBC_NoMAC", "stdlib/legacy_modes.oven", "cbc_mac_fixed_length_prf"),
        ("CBC_MAC", "stdlib/legacy_modes.oven", "cbc_mac_fixed_length_prf"),
        ("TextbookRSA", "stdlib/legacy_modes.oven", "cbc_mac_fixed_length_prf"),
        // Post-Quantum Lattice TLP (Layer-1 native)
        ("LatticeTLP", "stdlib/pq_tlp.oven", "lattice_tlp_pq_security"),
    ];

    let catalog = certified_self_hosted_primitives();
    assert_eq!(catalog.len(), 40);
    assert_eq!(expected.len(), 40);

    let mut seen = BTreeSet::new();
    for &(prim, module, theorem) in expected {
        assert!(seen.insert(prim), "duplicate expected entry: {prim}");
        let meta = lookup_self_hosted_certified(prim)
            .unwrap_or_else(|| panic!("missing self-hosted provenance for `{prim}`"));
        assert_eq!(meta.module, module, "wrong module for `{prim}`");
        assert_eq!(meta.theorem, theorem, "wrong theorem for `{prim}`");
    }

    // Resolve all primitives (including legacy/broken) and verify every registered Layer-1
    // primitive reports exact `self_hosted_module` while Layer-0 primitives report `None`.
    let all_res = resolve_primitive(&ResolveQuery::new().with_allow_legacy(true));
    let by_name: std::collections::BTreeMap<&str, Option<&str>> = all_res
        .candidates()
        .iter()
        .map(|c| (c.name.as_str(), c.self_hosted_module.as_deref()))
        .collect();

    for &(prim, module, _) in expected {
        if lookup_primitive(prim).is_some() {
            assert_eq!(
                by_name.get(prim).copied().flatten(),
                Some(module),
                "resolved candidate `{prim}` must report self_hosted_module `{module}`"
            );
        }
    }

    for layer0 in ["AES_GCM", "ChaCha20_Poly1305", "SHA256", "MLKEM", "DES", "MD5", "SHA1", "RC4", "CRC32"] {
        assert_eq!(
            by_name.get(layer0).copied().flatten(),
            None,
            "Layer-0 primitive `{layer0}` must not report self_hosted_module"
        );
    }
}

#[test]
fn test_lattice_tlp_qpt_stub_resolves_lattice_tlp_and_rejects_rsw_tlp() {
    // 1. Direct ResolveQuery: TIME_LOCK + threat QPT must uniquely resolve LatticeTLP (rejecting RSW TLP).
    let q = ResolveQuery::new()
        .with_cap(CapTag::TimeLock)
        .with_threat(ThreatLevel::Qpt);
    let outcome = resolve_primitive(&q);
    let names = outcome.candidate_names();
    assert!(
        names.contains("LatticeTLP"),
        "expected LatticeTLP for QPT TIME_LOCK query, got: {outcome:?}"
    );
    assert!(
        !names.contains("TLP"),
        "RSW TLP is QUANTUM_BROKEN and must be rejected under QPT threat"
    );
    let top = &outcome.candidates()[0];
    assert_eq!(top.name, "LatticeTLP");
    assert_eq!(top.quantum_bits, 128);
    assert_eq!(top.self_hosted_module.as_deref(), Some("stdlib/pq_tlp.oven"));

    // 2. Full .oven program resolution: stub MyTLP with properties: [TIME_LOCK] and threat: QPT
    let src = r#"
level L0

stub MyTLP:
  properties: [TIME_LOCK]
  threat: QPT
"#;
    let ast = parse(src).expect("stub MyTLP should parse cleanly");
    let report = resolve_program_stubs(&ast, &ResolveOptions::default());
    assert_eq!(report.entries.len(), 1);
    let entry = &report.entries[0];
    assert_eq!(entry.stub_name, "MyTLP");
    let cands = entry.outcome.candidates();
    assert!(
        !cands.is_empty(),
        "stub MyTLP (TIME_LOCK + QPT) must resolve, got: {:?}",
        entry.outcome
    );
    assert_eq!(cands[0].name, "LatticeTLP");
    assert!(
        cands.iter().all(|c| c.name != "TLP"),
        "RSW TLP must NOT appear for QPT stub MyTLP"
    );
}

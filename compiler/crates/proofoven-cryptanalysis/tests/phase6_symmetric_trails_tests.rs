#![forbid(unsafe_code)]

use std::time::Instant;

use proofoven_cryptanalysis::symmetric_trails::{
    analyze_boomerang_bct, compute_sbox_division_trails, da_rot_prob, find_impossible_differential,
    rx_add_prob, search_division_property, search_rotational_xor_arx, validate_bijective_sbox,
    BoomerangCipher, DivisionCipher, ImpossibleDiffCipher, RxArxCipher, AES_SBOX, ASCON_SBOX,
    PRESENT_SBOX, SKINNY_SBOX,
};

// ============================================================================
// 1. Impossible-Differential Search (AES-4r, Feistel-5r, Custom SPN, Non-Bijective)
// ============================================================================

#[test]
fn test_01_impossible_differential_aes4_and_feistel5() {
    let t0 = Instant::now();

    // Classic 4-round AES Biham-Biryukov-Shamir miss-in-the-middle impossible differential:
    let aes4 = find_impossible_differential(ImpossibleDiffCipher::Aes { rounds: 4 })
        .expect("AES 4-round impossible differential");
    assert!(aes4.impossible_found, "AES 4-round must find impossible differential");
    assert_eq!(aes4.contradiction_round, 2);
    assert_eq!(
        aes4.contradiction_positions.len(),
        12,
        "4-round AES miss-in-the-middle must contradict at 12 byte positions"
    );
    assert!(aes4.lrat_verified, "AES 4-round impossible-diff LRAT proof must verify");
    assert!(aes4.lrat_proof_steps > 0);
    assert_eq!(aes4.concrete_hits, 0, "no concrete AES-4r pair may hit impossible diff");
    assert!(aes4.concrete_verified);
    eprintln!("{}", aes4.summary);

    // 5-round AES: single-byte->single-byte miss-in-the-middle no longer contradicts:
    let aes5 = find_impossible_differential(ImpossibleDiffCipher::Aes { rounds: 5 })
        .expect("AES 5-round impossible differential check");
    assert!(!aes5.impossible_found);

    // Classic 5-round Knudsen bijective Feistel impossible differential `(a,0) -/-> (0,a)`:
    let feistel5 = find_impossible_differential(ImpossibleDiffCipher::Feistel {
        rounds: 5,
        sbox: Some(PRESENT_SBOX.to_vec()),
    })
    .expect("Feistel 5-round impossible differential");
    assert!(feistel5.impossible_found);
    assert_eq!(feistel5.contradiction_round, 3);
    assert!(feistel5.lrat_verified);
    assert_eq!(
        feistel5.concrete_trials, 256,
        "4-bit Feistel must exhaustively check all 256 input pairs"
    );
    assert_eq!(feistel5.concrete_hits, 0, "0 / 256 concrete hits for 5-round bijective Feistel");
    assert!(feistel5.concrete_verified);
    eprintln!("{}", feistel5.summary);

    // 4-round Feistel: `(a,0) -> (0,a)` IS possible -> `impossible_found == false`:
    let feistel4 = find_impossible_differential(ImpossibleDiffCipher::Feistel {
        rounds: 4,
        sbox: None,
    })
    .expect("Feistel 4-round check");
    assert!(!feistel4.impossible_found);

    // Non-bijective / malformed S-box rejection:
    let non_bijective = vec![0u8; 16];
    assert!(
        find_impossible_differential(ImpossibleDiffCipher::Feistel {
            rounds: 5,
            sbox: Some(non_bijective.clone()),
        })
        .is_err(),
        "non-bijective S-box must be cleanly rejected"
    );
    assert!(
        find_impossible_differential(ImpossibleDiffCipher::CustomSpn {
            name: "BadSize".to_string(),
            rounds: 4,
            branch_number: 5,
            sbox: vec![0, 1, 2],
        })
        .is_err(),
        "non-power-of-two S-box must be cleanly rejected"
    );

    assert!(
        t0.elapsed().as_millis() < 200,
        "impossible-differential tests took too long: {:?}",
        t0.elapsed()
    );
}

// ============================================================================
// 2. Boomerang / BCT MILP Search (AES, ToySpn16 PRESENT/SKINNY, SPECK-32/64)
// ============================================================================

#[test]
fn test_02_boomerang_bct_milp_aes_spn_and_speck() {
    let t0 = Instant::now();

    // (a) AES Boomerang BCT MILP (1+1+1 = 3 rounds and 2+1+2 = 5 rounds):
    let aes_b = analyze_boomerang_bct(BoomerangCipher::Aes {
        upper_rounds: 1,
        lower_rounds: 1,
    })
    .expect("AES 3-round boomerang BCT");
    assert_eq!(aes_b.max_bct, 6, "AES boomerang uniformity must be 6");
    assert!((aes_b.switch_prob - 6.0 / 256.0).abs() < 1e-12);
    assert_eq!(aes_b.quartet_hits, 6, "exact 6/256 AES S-box BCT quartets");
    // DS:EXT-GW5-78: single S-box BCT quartet does NOT verify full multi-round AES boomerang.
    assert!(!aes_b.verified);
    assert!(aes_b.witness_quartet.is_none());
    assert!(aes_b.total_boomerang_weight > 0.0);
    eprintln!("{}", aes_b.summary);

    // (b) ToySpn16 with PRESENT_SBOX (live concrete boomerang quartet re-execution!):
    let present_b = analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
        name: "MiniPRESENT-16".to_string(),
        sbox: PRESENT_SBOX.to_vec(),
        upper_rounds: 1,
        lower_rounds: 1,
    })
    .expect("MiniPRESENT-16 boomerang BCT");
    assert_eq!(present_b.max_bct, 16, "PRESENT 4-bit S-box max BCT is 16");
    assert!(present_b.quartet_hits > 0);
    assert!(present_b.witness_quartet.is_some());
    assert!(present_b.verified, "MiniPRESENT-16 concrete boomerang quartet must re-execute");
    eprintln!("{}", present_b.summary);

    // (c) ToySpn16 with SKINNY_SBOX:
    let skinny_b = analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
        name: "MiniSKINNY-16".to_string(),
        sbox: SKINNY_SBOX.to_vec(),
        upper_rounds: 1,
        lower_rounds: 1,
    })
    .expect("MiniSKINNY-16 boomerang BCT");
    assert!(skinny_b.max_bct >= 4);
    assert!(skinny_b.quartet_hits > 0);
    assert!(skinny_b.verified);
    eprintln!("{}", skinny_b.summary);

    // (d) SPECK-32/64 2+2=4-round ARX boomerang with concrete quartet verification:
    let speck_b = analyze_boomerang_bct(BoomerangCipher::Speck32 {
        upper_rounds: 2,
        lower_rounds: 2,
    })
    .expect("SPECK-32/64 4-round boomerang");
    assert_eq!(speck_b.total_rounds, 4);
    assert!(speck_b.quartet_hits > 0, "SPECK 4-round boomerang must hit concrete quartets");
    assert!(speck_b.verified);
    eprintln!("{}", speck_b.summary);

    // (e) Malformed / non-bijective S-box handling:
    let mut dup_sbox = PRESENT_SBOX.to_vec();
    dup_sbox[15] = dup_sbox[0];
    assert!(analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
        name: "NonBij".to_string(),
        sbox: dup_sbox,
        upper_rounds: 1,
        lower_rounds: 1,
    })
    .is_err());

    assert!(
        t0.elapsed().as_millis() < 200,
        "boomerang BCT tests took too long: {:?}",
        t0.elapsed()
    );
}

// ============================================================================
// 3. Rotational-XOR Trail Search (Exact KAT Brute-Force + SPECK + ChaCha)
// ============================================================================

#[test]
fn test_03_rotational_xor_kat_and_arx_search() {
    let t0 = Instant::now();

    // (a) Exhaustive brute-force KAT verification of `da_rot_prob` and `rx_add_prob` on n = 4 bits!
    let n = 4u32;
    let total_pairs = (1u32 << (2 * n)) as f64;
    let mask = (1u32 << n) - 1;
    let rotl_n = |v: u32, r: u32| -> u32 { ((v << r) | (v >> (n - r))) & mask };

    for r in 1..n {
        let mut pure_hits = 0usize;
        for x in 0..(1u32 << n) {
            for y in 0..(1u32 << n) {
                let lhs = (rotl_n(x, r) + rotl_n(y, r)) & mask;
                let rhs = rotl_n((x + y) & mask, r);
                if lhs == rhs {
                    pure_hits += 1;
                }
            }
        }
        let empirical = (pure_hits as f64) / total_pairs;
        let formula = da_rot_prob(r, n);
        let dp_zero = rx_add_prob(0, 0, 0, r, n);
        assert!(
            (empirical - formula).abs() < 1e-12,
            "da_rot_prob({r}, {n}) mismatch: empirical={empirical}, formula={formula}"
        );
        assert!(
            (empirical - dp_zero).abs() < 1e-12,
            "rx_add_prob(0,0,0,{r},{n}) mismatch: empirical={empirical}, dp={dp_zero}"
        );

        // Also check non-zero (alpha, beta, gamma) RX triples against exhaustive brute force!
        for &(a, b, g) in &[(1u32, 0, 1), (3, 5, 6), (0x8, 0x8, 0x0), (0xA, 0x3, 0x9)] {
            let mut rx_hits = 0usize;
            for x in 0..(1u32 << n) {
                for y in 0..(1u32 << n) {
                    let lhs = ((rotl_n(x, r) ^ a) + (rotl_n(y, r) ^ b)) & mask;
                    let rhs = rotl_n((x + y) & mask, r) ^ g;
                    if lhs == rhs {
                        rx_hits += 1;
                    }
                }
            }
            let exact = (rx_hits as f64) / total_pairs;
            let got = rx_add_prob(a, b, g, r, n);
            assert!(
                (exact - got).abs() < 1e-12,
                "rx_add_prob({a},{b},{g},{r},{n}) mismatch: exact={exact}, got={got}"
            );
        }
    }

    // (b) SPECK-32/64 reduced-round rotational-XOR distinguishers (rounds 2 and 3):
    for rounds in [2usize, 3] {
        let rep = search_rotational_xor_arx(RxArxCipher::Speck32 { rounds, rot: 1 })
            .unwrap_or_else(|e| panic!("SPECK {rounds}r RX failed: {e}"));
        assert!(rep.verified, "SPECK {rounds}r RX concrete witness must verify");
        assert!(rep.empirical_hits > 0);
        assert!(rep.predicted_rx_prob > 0.01);
        eprintln!("{}", rep.summary);
    }

    // (c) ChaCha quarter-round rotational-XOR distinguishers (1-round rot=1 and rot=7):
    for rot in [1u32, 7] {
        let rep = search_rotational_xor_arx(RxArxCipher::ChaChaQuarterRound { rounds: 1, rot })
            .unwrap_or_else(|e| panic!("ChaCha QR rot={rot} RX failed: {e}"));
        assert!(rep.verified, "ChaCha QR rot={rot} RX concrete witness must verify");
        assert!(rep.empirical_hits > 0);
        // Theoretical 1-QR pure rotational prob = da_rot_prob(rot, 32)^4:
        let expected = da_rot_prob(rot, 32).powi(4);
        assert!((rep.predicted_rx_prob - expected).abs() < 1e-12);
        eprintln!("{}", rep.summary);
    }

    assert!(
        t0.elapsed().as_millis() < 200,
        "rotational-XOR tests took too long: {:?}",
        t0.elapsed()
    );
}

// ============================================================================
// 4. Division-Property Integral Search (AES-3r, PRESENT-2r, Ascon-2r + LRAT)
// ============================================================================

#[test]
fn test_04_division_property_integral_aes_present_ascon_and_lrat() {
    let t0 = Instant::now();

    // (a) Exact ANF S-box division trail table KAT checks:
    let present_trails = compute_sbox_division_trails(&PRESENT_SBOX).expect("PRESENT division trails");
    assert_eq!(present_trails[0], vec![0]);
    assert!(
        present_trails[0xF].iter().all(|&v| v.count_ones() >= 2),
        "PRESENT degree-3 S-box must map u=0xF to weight >= 2 division vectors: {:?}",
        present_trails[0xF]
    );

    let ascon_trails = compute_sbox_division_trails(&ASCON_SBOX).expect("ASCON division trails");
    assert!(
        ascon_trails[0x1F].iter().all(|&v| v.count_ones() >= 3),
        "ASCON degree-2 5-bit S-box must map u=0x1F to weight >= 3 division vectors: {:?}",
        ascon_trails[0x1F]
    );

    // (b) AES-3r word-based integral distinguisher vs. AES-4r beyond-bound certification:
    let aes3 = search_division_property(DivisionCipher::Aes {
        rounds: 3,
        active_bytes: 1,
    })
    .expect("AES 3-round division property");
    assert!(aes3.integral_distinguisher_found);
    assert_eq!(aes3.balanced_outputs.len(), 16, "AES-3r must certify all 16 output bytes balanced");
    assert_eq!(aes3.concrete_multiset_size, 256);
    assert!(aes3.concrete_xor_sum_zero, "REAL 3-round AES XOR-sum over 256 plaintexts must be 0");
    // DS:EXT-GW5-74: no fake round-index tautology LRAT proof claimed.
    assert!(!aes3.lrat_verified);
    assert!(aes3.verified);
    eprintln!("{}", aes3.summary);

    let aes4 = search_division_property(DivisionCipher::Aes {
        rounds: 4,
        active_bytes: 1,
    })
    .expect("AES 4-round division property beyond bound");
    assert!(!aes4.integral_distinguisher_found);
    assert!(!aes4.certified_beyond_bound);
    assert!(!aes4.concrete_xor_sum_zero, "4-round AES breaks 1-active-byte balancedness");
    assert!(!aes4.lrat_verified);
    assert!(aes4.verified);
    eprintln!("{}", aes4.summary);

    // (c) PRESENT-64 4-round bit-based integral distinguisher vs. 5-round beyond-bound
    //     (Z'aba et al. FSE 2008 / Todo 2015: 1 active nibble -> R1 bijection, R2/R3 affine
    //      single-bit S-boxes, R4 degree <= 3 < 4 => ALL 64 output bits balanced through 4 rounds,
    //      breaking at round 5!):
    let p4 = search_division_property(DivisionCipher::Present {
        rounds: 4,
        active_nibbles: 1,
    })
    .expect("PRESENT 4-round division property");
    assert!(p4.integral_distinguisher_found);
    assert_eq!(p4.max_integral_rounds, 4);
    assert_eq!(p4.balanced_outputs.len(), 64);
    assert_eq!(p4.concrete_multiset_size, 16);
    assert!(
        p4.concrete_xor_sum_zero,
        "REAL 4-round PRESENT-64 XOR-sum over 16 plaintexts must be 0"
    );
    assert!(!p4.lrat_verified);
    assert!(p4.verified);
    eprintln!("{}", p4.summary);

    let p5 = search_division_property(DivisionCipher::Present {
        rounds: 5,
        active_nibbles: 1,
    })
    .expect("PRESENT 5-round division property");
    assert!(!p5.integral_distinguisher_found);
    assert!(!p5.certified_beyond_bound);
    assert!(!p5.concrete_xor_sum_zero, "5-round PRESENT-64 breaks 1-nibble balancedness");
    assert!(!p5.lrat_verified);
    assert!(p5.verified);
    eprintln!("{}", p5.summary);

    // (d) Ascon-320 3-round bit-based integral distinguisher vs. 4-round beyond-bound
    //     (R1 bijection -> deg_in_y <= 2^(R-1): 2^2 = 4 < 5 at R3 => all 320 bits balanced;
    //      2^3 = 8 >= 5 at R4 => breaks!):
    let a3 = search_division_property(DivisionCipher::Ascon {
        rounds: 3,
        active_columns: 1,
    })
    .expect("Ascon 3-round division property");
    assert!(a3.integral_distinguisher_found);
    assert_eq!(a3.max_integral_rounds, 3);
    assert_eq!(a3.balanced_outputs.len(), 320);
    assert_eq!(a3.concrete_multiset_size, 32);
    assert!(
        a3.concrete_xor_sum_zero,
        "REAL 3-round Ascon-320 XOR-sum over 32 states must be 0"
    );
    assert!(!a3.lrat_verified);
    assert!(a3.verified);
    eprintln!("{}", a3.summary);

    let a4 = search_division_property(DivisionCipher::Ascon {
        rounds: 4,
        active_columns: 1,
    })
    .expect("Ascon 4-round division property");
    assert!(!a4.integral_distinguisher_found);
    assert!(!a4.certified_beyond_bound);
    assert!(!a4.concrete_xor_sum_zero, "4-round Ascon-320 breaks 1-column balancedness");
    assert!(!a4.lrat_verified);
    assert!(a4.verified);
    eprintln!("{}", a4.summary);

    // (e) Malformed / non-bijective S-box handling:
    assert!(validate_bijective_sbox(&AES_SBOX).is_ok());
    assert!(validate_bijective_sbox(&[]).is_err());
    assert!(validate_bijective_sbox(&[0, 1, 2, 2]).is_err());
    assert!(validate_bijective_sbox(&[0, 1, 2, 99]).is_err());
    assert!(compute_sbox_division_trails(&[0, 1, 1, 3]).is_err());
    assert!(search_division_property(DivisionCipher::CustomSpn {
        name: "Malformed".to_string(),
        sbox: vec![0, 0, 0, 0],
        rounds: 2,
        active_words: 1,
    })
    .is_err());

    assert!(
        t0.elapsed().as_millis() < 200,
        "division-property tests took too long: {:?}",
        t0.elapsed()
    );
}

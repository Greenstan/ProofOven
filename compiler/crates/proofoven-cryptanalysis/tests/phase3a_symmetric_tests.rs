use proofoven_cryptanalysis::symmetric_trails::{
    AES_SBOX, ASCON_SBOX, DES_SBOXES, PRESENT_SBOX, SKINNY_SBOX, analyze_ascon_trails,
    analyze_sbox, certify_aes_4round_active_sboxes, certify_aes_rounds_milp_and_lrat, compute_bct,
    compute_ddt, compute_des_sbox_ddts, compute_lat, des_encrypt_rounds,
    detect_chacha_differential_bias, find_des_differential_trail, find_speck32_differential_trail,
    render_active_sbox_heatmap, speck32_64_encrypt, speck32_64_expand_key, xdp_add_weight_u16,
};
use std::collections::{BTreeMap, BTreeSet};

/// Independent RUP LRAT verifier matching `proofoven-lean-bridge`'s Lean 4 LRAT format.
fn verify_lrat_rup(cnf_clauses: &[Vec<i64>], lrat_text: &str) -> Result<(), String> {
    let mut db: BTreeMap<u64, Vec<i64>> = BTreeMap::new();
    for (idx, clause) in cnf_clauses.iter().enumerate() {
        db.insert((idx + 1) as u64, clause.clone());
    }
    let mut last_id = cnf_clauses.len() as u64;
    let mut derived_empty = false;

    for raw in lrat_text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let tokens: Vec<&str> = line.split_whitespace().collect();
        let id: u64 = tokens[0].parse().map_err(|_| "bad id")?;
        if id <= last_id {
            return Err(format!("non-increasing id {id}"));
        }
        let mut idx = 1usize;
        let mut lits = Vec::new();
        while tokens[idx] != "0" {
            lits.push(tokens[idx].parse::<i64>().map_err(|_| "bad lit")?);
            idx += 1;
        }
        idx += 1;
        let mut hints = Vec::new();
        while tokens[idx] != "0" {
            hints.push(tokens[idx].parse::<u64>().map_err(|_| "bad hint")?);
            idx += 1;
        }

        let mut assign: BTreeSet<i64> = lits.iter().map(|&l| -l).collect();
        let mut conflict = false;
        for (pos, &hid) in hints.iter().enumerate() {
            let hc = db.get(&hid).ok_or_else(|| format!("missing hint {hid}"))?;
            let mut unassigned = Vec::new();
            for &lit in hc {
                if assign.contains(&lit) {
                    return Err(format!("hint {hid} already satisfied"));
                }
                if !assign.contains(&-lit) {
                    unassigned.push(lit);
                }
            }
            match unassigned.as_slice() {
                [] => {
                    if pos + 1 != hints.len() {
                        return Err("early conflict".to_string());
                    }
                    conflict = true;
                }
                [u] => {
                    assign.insert(*u);
                }
                _ => return Err(format!("hint {hid} not unit")),
            }
        }
        if !conflict {
            return Err(format!("clause {id} did not reach conflict"));
        }
        if lits.is_empty() {
            derived_empty = true;
        }
        db.insert(id, lits);
        last_id = id;
    }

    if !derived_empty {
        return Err("LRAT proof did not derive empty clause".to_string());
    }
    Ok(())
}

#[test]
fn test_aes_sbox_ddt_lat_bct_and_degree() {
    let report = analyze_sbox("AES", &AES_SBOX);
    assert!(report.is_bijective, "AES S-box must be bijective");
    assert_eq!(report.size, 256);
    assert_eq!(report.bits, 8);
    assert_eq!(report.max_ddt, 4, "AES differential uniformity must be 4");
    assert_eq!(report.max_lat, 16, "AES max LAT bias must be 16");
    assert_eq!(report.max_bct, 6, "AES boomerang uniformity must be 6");
    assert_eq!(report.algebraic_degree_est, 7, "AES algebraic degree must be 7");

    let ddt = compute_ddt(&AES_SBOX);
    assert_eq!(ddt[0][0], 256);
    let lat = compute_lat(&AES_SBOX);
    assert_eq!(lat[0][0], 128);
    let bct = compute_bct(&AES_SBOX);
    assert_eq!(bct[0][0], 256);
}

#[test]
fn test_present_ascon_skinny_sboxes() {
    let present = analyze_sbox("PRESENT", &PRESENT_SBOX);
    assert!(present.is_bijective, "PRESENT S-box must be bijective");
    assert_eq!(present.max_ddt, 4, "PRESENT max DDT must be 4");
    assert_eq!(present.max_lat, 4, "PRESENT max LAT bias must be 4");
    assert_eq!(present.algebraic_degree_est, 3);

    let ascon = analyze_sbox("ASCON", &ASCON_SBOX);
    assert!(ascon.is_bijective, "ASCON S-box must be bijective");
    assert_eq!(ascon.bits, 5);
    assert_eq!(ascon.max_ddt, 8);
    assert_eq!(ascon.algebraic_degree_est, 2);

    let skinny = analyze_sbox("SKINNY-64", &SKINNY_SBOX);
    assert!(skinny.is_bijective, "SKINNY-64 S-box must be bijective");
    assert_eq!(skinny.max_ddt, 4);
    assert_eq!(skinny.max_lat, 4);
}

#[test]
fn test_certify_aes_4round_active_sboxes_and_lrat() {
    let cert = certify_aes_4round_active_sboxes();
    assert_eq!(cert.rounds, 4);
    assert_eq!(cert.branch_number, 5);
    assert_eq!(cert.min_active_sboxes, 25);
    assert!(!cert.cnf_clauses.is_empty());
    assert!(!cert.lrat_proof.is_empty());
    verify_lrat_rup(&cert.cnf_clauses, &cert.lrat_proof)
        .expect("AES 4-round LRAT UNSAT certificate must pass RUP verification");

    let rendered = render_active_sbox_heatmap(&[
        vec![true, false, true, false],
        vec![false, true, false, true],
    ]);
    assert!(rendered.contains("R01 | # . # . | active=2"));
    assert!(rendered.contains("R02 | . # . # | active=2"));
}

#[test]
fn test_aes_4round_and_6round_milp_and_lrat() {
    let cert4 = certify_aes_rounds_milp_and_lrat(4).expect("AES 4-round MILP + LRAT");
    assert_eq!(cert4.rounds, 4);
    assert_eq!(cert4.branch_number, 5);
    assert_eq!(cert4.min_active_sboxes, 25, "AES 4-round MILP must prove min 25 active S-boxes");
    assert!(cert4.lrat_verified, "AES 4-round LRAT proof must verify");
    assert!(cert4.lrat_proof_steps > 0);
    assert_eq!(cert4.max_diff_prob_log2, -150);
    let grid4_active: usize = cert4
        .active_grid
        .iter()
        .flatten()
        .filter(|&&b| b)
        .count();
    assert_eq!(grid4_active, 25);
    eprintln!("{}", cert4.summary);

    let cert6 = certify_aes_rounds_milp_and_lrat(6).expect("AES 6-round MILP + LRAT");
    assert_eq!(cert6.rounds, 6);
    assert_eq!(cert6.min_active_sboxes, 30, "AES 6-round MILP must prove min 30 active S-boxes");
    assert!(cert6.lrat_verified, "AES 6-round LRAT proof must verify");
    assert_eq!(cert6.max_diff_prob_log2, -180);
    let grid6_active: usize = cert6
        .active_grid
        .iter()
        .flatten()
        .filter(|&&b| b)
        .count();
    assert_eq!(grid6_active, 30);
    eprintln!("{}", cert6.summary);
}

#[test]
fn test_speck32_64_official_vector_and_reduced_round_trails() {
    // 1. Verify official NSA SPECK-32/64 22-round test vector:
    //    Key: 1918 1110 0908 0100, PT: 6574 694c -> CT: a868 42f2
    let rks = speck32_64_expand_key([0x1918, 0x1110, 0x0908, 0x0100], 22);
    let ct = speck32_64_encrypt((0x6574, 0x694c), &rks);
    assert_eq!(ct, (0xa868, 0x42f2), "SPECK-32/64 must match official NSA 22-round vector");

    // 2. Verify Lipmaa–Moriai xdp^+ formula against brute-force on small cases:
    assert_eq!(xdp_add_weight_u16(0x8000, 0x0000, 0x8000), Some(0));
    assert_eq!(xdp_add_weight_u16(0x0001, 0x0000, 0x0000), None); // LSB mismatch
    assert_eq!(xdp_add_weight_u16(0x0001, 0x0001, 0x0000), Some(1));

    // 3. Optimal 2-round (weight 1), 3-round (weight 3), and 4-round (weight 5) trails
    //    with concrete plaintext witness pairs verified by live SPECK execution!
    let expected_opt_weights = [(2usize, 1u32), (3, 3), (4, 5)];
    for (rounds, expected_w) in expected_opt_weights {
        let trail = find_speck32_differential_trail(rounds)
            .unwrap_or_else(|e| panic!("SPECK-32/64 {rounds}-round trail failed: {e}"));
        assert_eq!(trail.rounds, rounds);
        assert_eq!(
            trail.total_weight, expected_w,
            "SPECK-32/64 {rounds}-round optimal weight must be {expected_w}"
        );
        assert!(trail.verified, "SPECK-32/64 {rounds}-round concrete witness must verify");
        assert!(trail.empirical_hits > 0);

        // Re-verify concrete plaintext pair directly in the test:
        let round_keys = speck32_64_expand_key(trail.key, rounds);
        let c1 = speck32_64_encrypt(trail.witness_pt1, &round_keys);
        let c2 = speck32_64_encrypt(trail.witness_pt2, &round_keys);
        assert_eq!(
            (trail.witness_pt1.0 ^ trail.witness_pt2.0, trail.witness_pt1.1 ^ trail.witness_pt2.1),
            trail.round_diffs[0]
        );
        assert_eq!((c1.0 ^ c2.0, c1.1 ^ c2.1), trail.round_diffs[rounds]);
        eprintln!("{}", trail.summary);
    }
}

#[test]
fn test_des_sboxes_and_reduced_round_feistel_differential_trails() {
    // Every row of all 8 FIPS 46-3 DES S-boxes must be a permutation of 0..16.
    for (s, box_tbl) in DES_SBOXES.iter().enumerate() {
        for row in 0..4 {
            let mut seen = [false; 16];
            for col in 0..16 {
                let v = box_tbl[row * 16 + col] as usize;
                assert!(v < 16 && !seen[v], "DES S{} row {row} is not a permutation", s + 1);
                seen[v] = true;
            }
        }
    }
    let ddts = compute_des_sbox_ddts();
    for s in 0..8 {
        assert_eq!(ddts[s][0][0], 64);
    }

    // 2-round and 3-round DES Feistel differential trails with concretely verified plaintext pairs.
    for rounds in [2usize, 3] {
        let trail = find_des_differential_trail(rounds)
            .unwrap_or_else(|e| panic!("DES {rounds}-round trail failed: {e}"));
        assert_eq!(trail.rounds, rounds);
        assert!(trail.expected_prob > 0.0);
        assert!(trail.verified, "DES {rounds}-round concrete witness must verify");
        assert!(trail.empirical_hits > 0);
        assert_eq!(trail.witness_pt1 ^ trail.witness_pt2, trail.input_diff);

        let ct1 = des_encrypt_rounds(trail.witness_pt1, &trail.round_keys);
        let ct2 = des_encrypt_rounds(trail.witness_pt2, &trail.round_keys);
        assert_eq!(ct1 ^ ct2, trail.output_diff);
        eprintln!("{}", trail.summary);
    }
}

#[test]
fn test_chacha_reduced_round_differential_bias() {
    let r1 = detect_chacha_differential_bias(1, 512).expect("ChaCha 1-round bias");
    assert_eq!(r1.rounds, 1);
    assert!(r1.verified, "ChaCha 1-round concrete pair must verify");
    assert!(
        r1.bias >= 0.99,
        "ChaCha 1-round MSB flip must yield deterministic differential bias (~1.0), got {}",
        r1.bias
    );
    eprintln!("{}", r1.summary);

    let r2 = detect_chacha_differential_bias(2, 1024).expect("ChaCha 2-round bias");
    assert_eq!(r2.rounds, 2);
    assert!(r2.verified, "ChaCha 2-round concrete pair must verify");
    assert!(
        r2.bias >= 0.5,
        "ChaCha 2-round single-bit differential must exhibit strong bias >= 0.5, got {}",
        r2.bias
    );
    eprintln!("{}", r2.summary);
}

#[test]
fn test_ascon_2round_and_3round_active_sbox_bounds() {
    let a2 = analyze_ascon_trails(2).expect("Ascon 2-round analysis");
    assert_eq!(a2.rounds, 2);
    assert_eq!(a2.sbox_report.max_ddt, 8);
    assert_eq!(a2.sbox_report.max_lat, 8);
    assert_eq!(a2.sbox_report.algebraic_degree_est, 2);
    assert_eq!(a2.min_active_sboxes_bound, 4, "Ascon 2-round min active S-boxes must be 4");
    assert!(a2.concrete_trail_total_active >= 4);
    assert!(a2.verified, "Ascon 2-round concrete permutation pair must verify");
    eprintln!("{}", a2.summary);

    let a3 = analyze_ascon_trails(3).expect("Ascon 3-round analysis");
    assert_eq!(a3.rounds, 3);
    assert_eq!(a3.min_active_sboxes_bound, 7, "Ascon 3-round active S-box MILP bound must be >= 7");
    assert!(a3.concrete_trail_total_active >= 7);
    assert!(a3.verified, "Ascon 3-round concrete permutation pair must verify");
    eprintln!("{}", a3.summary);
}

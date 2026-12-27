use proofoven_cryptanalysis::symmetric_trails::{
    analyze_sbox, certify_aes_4round_active_sboxes, compute_bct, compute_ddt, compute_lat,
    render_active_sbox_heatmap, AES_SBOX, ASCON_SBOX, PRESENT_SBOX, SKINNY_SBOX,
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

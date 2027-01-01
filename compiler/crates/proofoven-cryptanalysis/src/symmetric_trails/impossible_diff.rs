use super::ascon::splitmix64_next;
use super::ciphers::{
    aes_encrypt_reduced_rounds, aes_mix_columns, aes_shift_rows, validate_bijective_sbox,
};
use super::impossible_diff_cnf::{
    ImpossibleDiffCipher, ImpossibleDifferentialReport, TruncState, aes_trunc_inv_shift_rows,
    aes_trunc_mds_columns, aes_trunc_shift_rows, build_feistel_miss_in_middle_lrat_cnf,
    build_spn_miss_in_middle_lrat_cnf, feistel_f_mask, feistel_xor_mask,
};
use super::sbox::{AES_SBOX, PRESENT_SBOX};

/// Search for and certify an `R`-round miss-in-the-middle impossible differential,
/// returning a machine-verified LRAT UNSAT proof and concrete empirical/exhaustive verification.
pub fn find_impossible_differential(
    cipher: ImpossibleDiffCipher,
) -> Result<ImpossibleDifferentialReport, String> {
    match cipher {
        ImpossibleDiffCipher::Aes { rounds } => {
            if rounds < 2 {
                return Err("AES impossible-differential search requires rounds >= 2".to_string());
            }
            find_spn_impossible_differential("AES-128", rounds, 5, &AES_SBOX, true)
        }
        ImpossibleDiffCipher::CustomSpn {
            name,
            rounds,
            branch_number,
            sbox,
        } => {
            validate_bijective_sbox(&sbox)?;
            if rounds < 2 {
                return Err(format!("{name} impossible-differential search requires rounds >= 2"));
            }
            if !(2..=5).contains(&branch_number) {
                return Err(format!(
                    "{name} branch_number {branch_number} must be in 2..=5 for 4-word columns"
                ));
            }
            find_spn_impossible_differential(&name, rounds, branch_number, &sbox, false)
        }
        ImpossibleDiffCipher::Feistel { rounds, sbox } => {
            if rounds < 2 {
                return Err("Feistel impossible-differential search requires rounds >= 2".to_string());
            }
            let f_sbox = match sbox {
                Some(sb) => {
                    validate_bijective_sbox(&sb)?;
                    sb
                }
                None => PRESENT_SBOX.to_vec(),
            };
            let n = f_sbox.len();
            let mask = (n - 1) as u8;

            // Symbolic Feistel forward/backward propagation over `{0, a, other}` for `(a, 0) -/-> (0, a)`:
            // Automatically catches 2r, 3r, and 5r impossible differentials (and leaves 4r SAT/possible).
            let mut fwd_states = vec![(0b010u8, 0b001u8)];
            for _ in 0..rounds {
                let (l, r) = *fwd_states.last().unwrap();
                fwd_states.push((r, feistel_xor_mask(l, feistel_f_mask(r))));
            }
            let mut bwd_states = vec![(0u8, 0u8); rounds + 1];
            bwd_states[rounds] = (0b001u8, 0b010u8);
            for r in (0..rounds).rev() {
                let (nl, nr) = bwd_states[r + 1];
                bwd_states[r] = (feistel_xor_mask(nr, feistel_f_mask(nl)), nl);
            }
            let mut found_mid: Option<(usize, Vec<usize>)> = None;
            // Prefer interior split `rounds / 2`..`rounds` matching Knudsen's round-3 split on 5r.
            let mut split_order: Vec<usize> = (1..=rounds).collect();
            split_order.sort_by_key(|&m| ((m as isize) - ((rounds + 1) / 2) as isize).unsigned_abs());
            for mr in split_order {
                let mut pos = Vec::new();
                if (fwd_states[mr].0 & bwd_states[mr].0) == 0 {
                    pos.push(0);
                }
                if (fwd_states[mr].1 & bwd_states[mr].1) == 0 {
                    pos.push(1);
                }
                if !pos.is_empty() {
                    found_mid = Some((mr, pos));
                    break;
                }
            }
            let impossible_found = found_mid.is_some();
            let (contradiction_round, contradiction_positions) =
                found_mid.unwrap_or((0, Vec::new()));
            let (lrat_verified, lrat_proof_steps, lrat_proof_text) = if impossible_found {
                build_feistel_miss_in_middle_lrat_cnf(rounds, contradiction_round)?
            } else {
                (false, 0, String::new())
            };

            // Concrete execution of the real `rounds`-round bijective Feistel cipher using `f_sbox`:
            let round_keys: Vec<u8> = (0..rounds)
                .map(|r| ((r as u8).wrapping_mul(5).wrapping_add(3)) & mask)
                .collect();
            let feistel_enc = |mut l: u8, mut r: u8| -> (u8, u8) {
                for &rk in &round_keys {
                    let nl = r;
                    let nr = l ^ f_sbox[((r ^ rk) & mask) as usize];
                    l = nl;
                    r = nr;
                }
                (l, r)
            };

            let delta_a: u8 = 1;
            let mut concrete_trials = 0usize;
            let mut concrete_hits = 0usize;
            if n <= 16 {
                // Exhaustive 100% check over the entire `N x N` codebook (256 pairs for 4-bit)!
                for l0 in 0..n as u8 {
                    for r0 in 0..n as u8 {
                        let (c1l, c1r) = feistel_enc(l0, r0);
                        let (c2l, c2r) = feistel_enc(l0 ^ delta_a, r0);
                        concrete_trials += 1;
                        if (c1l ^ c2l) == 0 && (c1r ^ c2r) == delta_a {
                            concrete_hits += 1;
                        }
                    }
                }
            } else {
                let mut rng = 0x517C_C1B7_2722_0A95_u64 ^ (rounds as u64);
                for _ in 0..4096 {
                    rng = splitmix64_next(rng);
                    let l0 = (rng & 0xFF) as u8 & mask;
                    let r0 = ((rng >> 8) & 0xFF) as u8 & mask;
                    let (c1l, c1r) = feistel_enc(l0, r0);
                    let (c2l, c2r) = feistel_enc(l0 ^ delta_a, r0);
                    concrete_trials += 1;
                    if (c1l ^ c2l) == 0 && (c1r ^ c2r) == delta_a {
                        concrete_hits += 1;
                    }
                }
            }

            let concrete_verified = if impossible_found {
                concrete_hits == 0
            } else {
                true
            };
            let mask_to_trunc = |m: u8| match m {
                0b001 => TruncState::Zero,
                0b010 => TruncState::Active,
                0b110 => TruncState::Active,
                _ => TruncState::Unknown,
            };
            let (forward_mid_states, backward_mid_states) = if impossible_found {
                let (fl, fr) = fwd_states[contradiction_round];
                let (bl, br) = bwd_states[contradiction_round];
                (
                    vec![mask_to_trunc(fl), mask_to_trunc(fr)],
                    vec![mask_to_trunc(bl), mask_to_trunc(br)],
                )
            } else {
                (
                    vec![TruncState::Unknown, TruncState::Unknown],
                    vec![TruncState::Unknown, TruncState::Unknown],
                )
            };
            let summary = if impossible_found {
                format!(
                    "Feistel {rounds}-round miss-in-the-middle impossible differential (a, 0) -/-> (0, a): \
                     contradiction at round {contradiction_round} half {contradiction_positions:?}, \
                     LRAT verified={lrat_verified} ({lrat_proof_steps} steps), \
                     concrete hits={concrete_hits}/{concrete_trials}"
                )
            } else {
                format!(
                    "Feistel {rounds}-round: no (a, 0) -/-> (0, a) miss-in-the-middle contradiction \
                     (concrete hits={concrete_hits}/{concrete_trials})"
                )
            };

            Ok(ImpossibleDifferentialReport {
                cipher: format!("Balanced Feistel ({}-bit F)", n.trailing_zeros()),
                rounds,
                impossible_found,
                input_pattern: "(a != 0, 0)".to_string(),
                output_pattern: "(0, a)".to_string(),
                contradiction_round,
                contradiction_positions,
                forward_mid_states,
                backward_mid_states,
                lrat_verified,
                lrat_proof_steps,
                lrat_proof_text,
                concrete_trials,
                concrete_hits,
                concrete_verified,
                summary,
            })
        }
    }
}

fn find_spn_impossible_differential(
    name: &str,
    rounds: usize,
    branch_number: usize,
    sbox: &[u8],
    is_aes: bool,
) -> Result<ImpossibleDifferentialReport, String> {
    // Forward truncated propagation from single active word at (row=0, col=0):
    //   Each round r < rounds-1 applies SB (bijective -> preserves TruncState), SR, MC.
    // Backward truncated propagation from single active word at (row=0, col=0) after final round
    //   (no final MC): InvSR, InvSB, then for preceding rounds InvMC, InvSR, InvSB.
    let mut best: Option<(usize, Vec<usize>, [TruncState; 16], [TruncState; 16])> = None;

    // Test split points starting with the balanced split `rounds / 2` (e.g., round 2 for AES-4r),
    // then remaining splits in 1..rounds.
    let mut split_order: Vec<usize> = Vec::with_capacity(rounds);
    let balanced = (rounds / 2).max(1);
    split_order.push(balanced);
    for mr in 1..rounds {
        if mr != balanced {
            split_order.push(mr);
        }
    }
    for mid_round in split_order {
        let mut fwd = [TruncState::Zero; 16];
        fwd[0] = TruncState::Active;
        for _ in 0..mid_round {
            fwd = aes_trunc_shift_rows(&fwd);
            fwd = aes_trunc_mds_columns(&fwd, branch_number);
        }

        // Backward from output of `rounds`-th round (without final MC) back to after `mid_round` MC:
        let bwd_rounds = rounds - mid_round;
        let mut bwd = [TruncState::Zero; 16];
        bwd[0] = TruncState::Active;
        // Final round has only InvSR + InvSB (no InvMC):
        bwd = aes_trunc_inv_shift_rows(&bwd);
        for _ in 1..bwd_rounds {
            bwd = aes_trunc_mds_columns(&bwd, branch_number);
            bwd = aes_trunc_inv_shift_rows(&bwd);
        }

        let mut contradictions = Vec::new();
        for pos in 0..16 {
            if matches!(
                (fwd[pos], bwd[pos]),
                (TruncState::Active, TruncState::Zero) | (TruncState::Zero, TruncState::Active)
            ) {
                contradictions.push(pos);
            }
        }
        if !contradictions.is_empty() {
            best = Some((mid_round, contradictions, fwd, bwd));
            break;
        }
    }

    let (impossible_found, contradiction_round, contradiction_positions, fwd_mid, bwd_mid) =
        match best {
            Some((mr, pos, f, b)) => (true, mr, pos, f.to_vec(), b.to_vec()),
            None => (
                false,
                0,
                Vec::new(),
                vec![TruncState::Unknown; 16],
                vec![TruncState::Unknown; 16],
            ),
        };

    let (lrat_verified, lrat_proof_steps, lrat_proof_text) = if impossible_found {
        build_spn_miss_in_middle_lrat_cnf(rounds, contradiction_round, branch_number)?
    } else {
        (false, 0, String::new())
    };

    // Concrete empirical verification using real AES rounds or an 8-bit MDS SPN using `sbox`.
    let can_simulate_spn = is_aes || (sbox.len() == 256 && branch_number == 5);
    let concrete_trials = if can_simulate_spn { 2048usize } else { 0usize };
    let mut concrete_hits = 0usize;
    if is_aes {
        let rks: Vec<[u8; 16]> = (0..=rounds)
            .map(|r| {
                let mut k = [0u8; 16];
                for (i, slot) in k.iter_mut().enumerate() {
                    *slot = ((r * 31 + i * 17 + 0x5A) & 0xFF) as u8;
                }
                k
            })
            .collect();
        let mut rng = 0xA3E5_0004_1234_5678_u64 ^ (rounds as u64);
        for _ in 0..concrete_trials {
            let mut p1 = [0u8; 16];
            for chunk in p1.chunks_mut(8) {
                rng = splitmix64_next(rng);
                chunk.copy_from_slice(&rng.to_le_bytes());
            }
            let mut p2 = p1;
            p2[0] ^= 0x01; // Single active byte at (row=0, col=0)
            let c1 = aes_encrypt_reduced_rounds(p1, rounds, &rks, false);
            let c2 = aes_encrypt_reduced_rounds(p2, rounds, &rks, false);
            let only_byte0_active = (c1[0] ^ c2[0]) != 0
                && (1..16).all(|idx| (c1[idx] ^ c2[idx]) == 0);
            if only_byte0_active {
                concrete_hits += 1;
            }
        }
    } else if can_simulate_spn {
        let rks: Vec<[u8; 16]> = (0..=rounds)
            .map(|r| {
                let mut k = [0u8; 16];
                for (i, slot) in k.iter_mut().enumerate() {
                    *slot = ((r * 37 + i * 19 + 0x3C) & 0xFF) as u8;
                }
                k
            })
            .collect();
        let sim_custom = |mut st: [u8; 16]| -> [u8; 16] {
            for i in 0..16 {
                st[i] ^= rks[0][i];
            }
            for r in 0..rounds {
                for b in &mut st {
                    *b = sbox[*b as usize];
                }
                aes_shift_rows(&mut st);
                if r + 1 < rounds {
                    aes_mix_columns(&mut st);
                }
                for i in 0..16 {
                    st[i] ^= rks[r + 1][i];
                }
            }
            st
        };
        let mut rng = 0xC591_0004_1234_5678_u64 ^ (rounds as u64);
        for _ in 0..concrete_trials {
            let mut p1 = [0u8; 16];
            for chunk in p1.chunks_mut(8) {
                rng = splitmix64_next(rng);
                chunk.copy_from_slice(&rng.to_le_bytes());
            }
            let mut p2 = p1;
            p2[0] ^= 0x01;
            let c1 = sim_custom(p1);
            let c2 = sim_custom(p2);
            let only_byte0_active = (c1[0] ^ c2[0]) != 0
                && (1..16).all(|idx| (c1[idx] ^ c2[idx]) == 0);
            if only_byte0_active {
                concrete_hits += 1;
            }
        }
    }

    let concrete_verified = if impossible_found {
        can_simulate_spn && concrete_hits == 0
    } else {
        can_simulate_spn
    };
    let summary = if impossible_found {
        format!(
            "{name} {rounds}-round impossible differential: 1 active byte -> 1 active byte \
             contradicts at round {contradiction_round} across {} positions ({contradiction_positions:?}), \
             LRAT verified={lrat_verified} ({lrat_proof_steps} steps), \
             concrete hits={concrete_hits}/{concrete_trials}",
            contradiction_positions.len()
        )
    } else {
        format!(
            "{name} {rounds}-round: no single-byte miss-in-the-middle contradiction found \
             (branch_number={branch_number})"
        )
    };

    Ok(ImpossibleDifferentialReport {
        cipher: name.to_string(),
        rounds,
        impossible_found,
        input_pattern: "1 active byte at (0,0), 15 zero bytes".to_string(),
        output_pattern: "1 active byte at (0,0), 15 zero bytes (before final MC)".to_string(),
        contradiction_round,
        contradiction_positions,
        forward_mid_states: fwd_mid,
        backward_mid_states: bwd_mid,
        lrat_verified,
        lrat_proof_steps,
        lrat_proof_text,
        concrete_trials,
        concrete_hits,
        concrete_verified,
        summary,
    })
}


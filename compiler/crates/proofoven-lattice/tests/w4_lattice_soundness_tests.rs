use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_lattice::{
    babai_nearest_plane, babai_rounding, bkz_reduce_with_transform, boneh_durfee_factor,
    boneh_durfee_factor_with_deadline, contains, coppersmith_factor_roots, coppersmith_small_root,
    coppersmith_small_root_with_budget, cvp_enum, det_bigint, det_sq, dual_scaled,
    gpv_smoothing_param_z, gram_schmidt, is_full_rank, knapsack_lattice, lattice_rank,
    lll_reduce_with_transform_budget, lll_reduce_with_transform_budget_deadline, mat_mul_bigint,
    roca_fingerprint, sample_discrete_gaussian_lattice, sample_discrete_gaussian_z,
    satisfies_gpv_smoothing, solve_hnp_lattice, svp_enum, vec_norm_sq, verify_lovasz,
    wiener_continued_fraction_check, HnpSample,
};

fn bi(s: &str) -> BigInt {
    if let Some(hex) = s.strip_prefix("0x") {
        BigInt::parse_bytes(hex.as_bytes(), 16).unwrap()
    } else {
        BigInt::parse_bytes(s.as_bytes(), 10).unwrap()
    }
}

fn mod_norm(a: &BigInt, n: &BigInt) -> BigInt {
    let r = a % n;
    if r.is_negative() { r + n } else { r }
}

fn mod_inv(a: &BigInt, n: &BigInt) -> BigInt {
    let eg = mod_norm(a, n).extended_gcd(n);
    assert!(eg.gcd.is_one());
    mod_norm(&eg.x, n)
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn next_u128(&mut self) -> u128 {
        ((self.next_u64() as u128) << 64) | (self.next_u64() as u128)
    }
    fn next_bigint_bits(&mut self, bits: usize) -> BigInt {
        let mut acc = BigInt::zero();
        let mut rem = bits;
        while rem > 0 {
            let take = rem.min(64);
            let w = if take == 64 {
                self.next_u64()
            } else {
                self.next_u64() & ((1u64 << take) - 1)
            };
            acc = (acc << take) | BigInt::from(w);
            rem -= take;
        }
        acc
    }
}

// ===========================================================================
// 1. Boneh-Durfee (R2-SLV-01): 0.25 < delta < 0.292 recovery + 0 FP
// ===========================================================================

#[test]
fn boneh_durfee_recovers_above_wiener_bound_and_rejects_strong_keys() {
    // Case A: 256-bit N, 67-bit d (delta = 0.2622 > 0.25, beyond Wiener)
    let p_a = bi("0xdf724d2e97158c9d5c956363b2be77bb");
    let q_a = bi("0xcdc0a54109e2e2ecd5262e13ebe5dfcf");
    let n_a = bi("0xb396adc5a2533fa91f4209f54af3a2ac1cd1bc5dcb817d8f460b6f7c3595b535");
    let e_a = bi("0x92f872ba9d729432588dccf96c31d1ce0ed6b4b97d9e673de275478ec3fea21");
    let d_a = bi("0x7f8318cbaae0458c1");
    assert_eq!(&p_a * &q_a, n_a);
    assert_eq!(wiener_continued_fraction_check(&n_a, &e_a), None);

    let mut ops_a = 50_000_000u64;
    let w_a = boneh_durfee_factor(&n_a, &e_a, 0.265, 5, 2, &mut ops_a)
        .or_else(|| boneh_durfee_factor(&n_a, &e_a, 0.265, 6, 2, &mut ops_a))
        .expect("Boneh-Durfee must recover 256-bit key with delta=0.2622");
    assert_eq!(&w_a.p * &w_a.q, n_a);
    assert!(w_a.p > BigInt::one() && w_a.q > BigInt::one());
    assert_eq!(w_a.d, d_a);
    let phi_a = (&w_a.p - 1) * (&w_a.q - 1);
    assert_eq!((&e_a * &w_a.d) % &phi_a, BigInt::one());

    // Case B: 256-bit N, 69-bit d (delta = 0.2669 > 0.25, strictly above Case A)
    let p_b = bi("0xc6debf68d067ff02a84a48558b64e079");
    let q_b = bi("0xdfabfde460794a286065eeb7a6033efb");
    let n_b = bi("0xadc1a4c1b50c9c9692ba49d1db306a27a16e31e3a017ecc3ad47a3de31b064a3");
    let e_b = bi("0x40494f504aad1ff892086ad71d2f7a58e0af0ad2da3f1aca510fd0e7bc55cca9");
    let d_b = bi("0x12101ae3303dee50a9");
    assert_eq!(&p_b * &q_b, n_b);
    assert_eq!(wiener_continued_fraction_check(&n_b, &e_b), None);

    let mut ops_b = 50_000_000u64;
    let w_b = boneh_durfee_factor(&n_b, &e_b, 0.27, 6, 2, &mut ops_b)
        .or_else(|| boneh_durfee_factor(&n_b, &e_b, 0.27, 7, 3, &mut ops_b))
        .expect("Boneh-Durfee must recover 256-bit key with delta=0.2669");
    assert_eq!(&w_b.p * &w_b.q, n_b);
    assert_eq!(w_b.d, d_b);

    // Zero-FP checks: standard e = 65537 (large d) and mismatched (n_a, e_b) must return None.
    let mut ops_neg1 = 20_000_000u64;
    assert_eq!(
        boneh_durfee_factor(&n_a, &BigInt::from(65537u32), 0.27, 4, 2, &mut ops_neg1),
        None
    );
    let mut ops_neg2 = 20_000_000u64;
    assert_eq!(boneh_durfee_factor(&n_a, &e_b, 0.27, 4, 2, &mut ops_neg2), None);
    let mut ops_neg3 = 20_000_000u64;
    assert_eq!(boneh_durfee_factor(&n_a, &e_a, f64::NAN, 4, 2, &mut ops_neg3), None);
}

#[test]
fn boneh_durfee_recovers_512bit_above_wiener_bound() {
    let n = bi(
        "0x9f18c6c6f3c2c277a964e52d0503378f0b17ddb4cdad7cb2bd517fc1c86d668d\
         887027595873817f6038646438c3ce71ccbf98c80e319110faabe894b11027b1",
    );
    let e = bi(
        "0x389c5518edc4360383176f6c5bb4b227ddac71de8ef66e820290ca540db9fd63\
         b61b0bb981f8b4649f96f16d82f724a53033da6c79f213a1a7fdeaa3c7fd83b5",
    );
    let d = bi("0x28d289480c69bf68c4129df6f4330d4539");
    assert_eq!(wiener_continued_fraction_check(&n, &e), None);

    let mut ops = 50_000_000u64;
    let w = boneh_durfee_factor(&n, &e, 0.265, 5, 2, &mut ops)
        .or_else(|| boneh_durfee_factor(&n, &e, 0.265, 6, 2, &mut ops))
        .expect("Boneh-Durfee must recover 512-bit key with delta=0.2608");
    assert_eq!(&w.p * &w.q, n);
    assert_eq!(w.d, d);
}

// ===========================================================================
// 2. lll / bkz / structure (R2-SLV-05, R2-SLV-08, DEEP-LAT-10, DEEP-LAT-14)
// ===========================================================================

#[test]
fn peeling_exceeds_424bit_cap_for_babai_cvp_and_gaussian() {
    let id2 = vec![
        vec![BigInt::one(), BigInt::zero()],
        vec![BigInt::zero(), BigInt::one()],
    ];
    // Construct 511-bit and 1500-bit exact lattice points with non-zero low bits
    let mut c_511 = BigInt::from(12345u64);
    for k in 0..10u32 {
        c_511 += BigInt::one() << (510 - 55 * k);
    }
    let mut c_1500 = BigInt::from(12345u64);
    for k in 0..12u32 {
        c_1500 += BigInt::one() << (1500 - 60 * k);
    }

    let mut rng = SplitMix64::new(42);
    for c in [c_511, c_1500] {
        let target = vec![c.clone(), BigInt::zero()];
        assert_eq!(babai_nearest_plane(&id2, &target), target);

        let (exact, hit) = cvp_enum(&id2, &target, 50_000);
        assert!(!hit, "exact point should not hit budget");
        assert_eq!(exact, Some(target.clone()));

        let g = sample_discrete_gaussian_lattice(&id2, &target, 2.0, &mut || rng.next_u64())
            .expect("gaussian sampling at huge center must succeed");
        let diff_0 = (&g[0] - &c).abs();
        let diff_1 = g[1].abs();
        assert!(diff_0 < BigInt::from(40), "huge center shift on x: {diff_0}");
        assert!(diff_1 < BigInt::from(40), "huge center shift on y: {diff_1}");
    }
}

#[test]
fn babai_rounding_avoids_catastrophic_f64_cancellation() {
    // R2-SLV-08 exact counterexample: B = [[1,0,0],[2^200,1,0],[2^200+2^140,0,1]], t = [0,1,-1]
    // Exact: t = 2^140 * b0 + b1 - b2 (distance 0).
    let two_200: BigInt = BigInt::one() << 200;
    let two_140: BigInt = BigInt::one() << 140;
    let basis = vec![
        vec![BigInt::one(), BigInt::zero(), BigInt::zero()],
        vec![two_200.clone(), BigInt::one(), BigInt::zero()],
        vec![&two_200 + &two_140, BigInt::zero(), BigInt::one()],
    ];
    let target = vec![BigInt::zero(), BigInt::one(), -BigInt::one()];
    let got = babai_rounding(&basis, &target);
    assert_eq!(got, target, "babai_rounding must recover exact lattice vector with 0 error");
    assert!(contains(&basis, &got));

    // Also verify rectangular 2x3 exact lattice point with cancellation
    let rect = vec![
        vec![BigInt::one(), BigInt::zero(), BigInt::zero()],
        vec![&two_200 + &two_140, BigInt::one(), BigInt::zero()],
    ];
    let t_rect = vec![two_140.clone(), BigInt::one(), BigInt::from(7)];
    let got_rect = babai_rounding(&rect, &t_rect);
    assert_eq!(got_rect, vec![two_140, BigInt::one(), BigInt::zero()]);
    assert!(contains(&rect, &got_rect));
}

#[test]
fn scaled_gso_exact_fallback_preserves_skewed_independent_rows() {
    // DEEP-LAT-10: ||b*_1|| = 1, ||b_1|| = 3e15 -> ratio 3.3e-16 < 1e-14
    let basis = vec![
        vec![bi("10000000000000000"), BigInt::zero()],
        vec![bi("3000000000000000"), BigInt::one()],
    ];
    let (mu, b_star, norm_sq) = gram_schmidt(&basis);
    assert!((mu[1][0] - 0.3).abs() < 1e-12, "mu[1][0] = {}", mu[1][0]);
    assert!((b_star[1][0]).abs() < 1e-9, "b_star[1][0] = {}", b_star[1][0]);
    assert!((b_star[1][1] - 1.0).abs() < 1e-12, "b_star[1][1] = {}", b_star[1][1]);
    assert!((norm_sq[1] - 1.0).abs() < 1e-12, "norm_sq[1] = {}", norm_sq[1]);

    let target = vec![BigInt::zero(), BigInt::one()];
    let cvp = babai_nearest_plane(&basis, &target);
    assert_eq!(cvp[1], BigInt::one(), "babai must preserve y-component");

    let mut rng = SplitMix64::new(0xabcd);
    let mut nonzero_y = 0;
    for _ in 0..20 {
        let s = sample_discrete_gaussian_lattice(&basis, &[BigInt::zero(), BigInt::zero()], 1e17, &mut || rng.next_u64())
            .expect("sampling on skewed full-rank basis must succeed");
        assert!(contains(&basis, &s));
        if !s[1].is_zero() {
            nonzero_y += 1;
        }
    }
    assert!(nonzero_y > 10, "expected full 2D lattice support, nonzero_y = {nonzero_y}");

    // Control: genuinely linearly dependent row must still have norm_sq == 0.0
    let dep = vec![
        vec![BigInt::from(1), BigInt::from(2)],
        vec![BigInt::from(2), BigInt::from(4)],
    ];
    let (_, _, dep_nsq) = gram_schmidt(&dep);
    assert_eq!(dep_nsq[1], 0.0);
}

#[test]
fn lll_and_bkz_do_not_silently_clamp_parameters() {
    // DEEP-LAT-14: delta = 1.0 must actually satisfy verify_lovasz(..., 1.0)
    let l2 = vec![
        vec![BigInt::from(10000), BigInt::zero()],
        vec![BigInt::zero(), BigInt::from(9998)],
    ];
    let (red, u, hit) = lll_reduce_with_transform_budget(&l2, 1.0, 200_000);
    assert!(!hit);
    assert_eq!(mat_mul_bigint(&u, &l2), red);
    assert_eq!(det_bigint(&u).abs(), BigInt::one());
    assert!(verify_lovasz(&red, 1.0), "lll(1.0) must satisfy is_lll_reduced(1.0)");
    assert_eq!(vec_norm_sq(&red[0]), BigInt::from(9998 * 9998));

    // Out-of-range delta must NOT be silently clamped or claim reduced
    for bad_delta in [0.25, 0.2, 1.01, f64::NAN, f64::INFINITY] {
        let (unchanged, u_id, bad_hit) = lll_reduce_with_transform_budget(&l2, bad_delta, 1000);
        assert!(bad_hit, "invalid delta={bad_delta} must flag failure/budget_hit");
        assert_eq!(unchanged, l2);
        assert_eq!(det_bigint(&u_id).abs(), BigInt::one());
        assert!(!verify_lovasz(&l2, bad_delta));
    }

    // BKZ honors block_size = 60 (> 40) and max_tours = 100 (> 64), and rejects block_size < 2
    let b3 = vec![
        vec![BigInt::from(1), BigInt::from(1), BigInt::from(1)],
        vec![BigInt::from(-1), BigInt::from(0), BigInt::from(2)],
        vec![BigInt::from(3), BigInt::from(5), BigInt::from(6)],
    ];
    let (b_bkz, u_bkz, hit_bkz) = bkz_reduce_with_transform(&b3, 60, 100, 50_000);
    assert!(!hit_bkz);
    assert_eq!(mat_mul_bigint(&u_bkz, &b3), b_bkz);
    assert_eq!(det_bigint(&u_bkz).abs(), BigInt::one());
    assert!(vec_norm_sq(&b_bkz[0]) <= BigInt::from(2));

    let (_, _, bad_beta_hit) = bkz_reduce_with_transform(&b3, 1, 4, 10_000);
    assert!(bad_beta_hit, "block_size < 2 must not silently clamp to 2");

    // 1024-bit sheared basis reduces cleanly without hitting pass caps
    let mut rng = SplitMix64::new(0x1024_cafe);
    let s1024 = (BigInt::one() << 1020) + rng.next_bigint_bits(1015);
    let b_huge = vec![
        vec![BigInt::from(17), BigInt::from(17) * &s1024, BigInt::zero()],
        vec![BigInt::zero(), BigInt::from(29), BigInt::from(29) * (&s1024 >> 3)],
        vec![BigInt::zero(), BigInt::zero(), BigInt::from(43)],
    ];
    let (red_h, u_h, hit_h) = lll_reduce_with_transform_budget(&b_huge, 0.99, 200_000);
    assert!(!hit_h);
    assert_eq!(mat_mul_bigint(&u_h, &b_huge), red_h);
    assert!(verify_lovasz(&red_h, 0.99));
}

// ===========================================================================
// 3. sampling.rs (DEEP-LAT-08): no hang, no 1e12 truncation, exact distribution
// ===========================================================================

#[test]
fn sampling_small_sigma_half_center_terminates_and_is_symmetric() {
    // DEEP-LAT-08 hang repro: sigma / ||b*_i|| = 0.005, c_frac = 0.5
    let basis = vec![
        vec![BigInt::from(200), BigInt::zero()],
        vec![BigInt::zero(), BigInt::from(200)],
    ];
    let center = vec![BigInt::from(100), BigInt::zero()];
    let mut rng = SplitMix64::new(0x5eed);

    let mut count_0 = 0usize;
    let mut count_200 = 0usize;
    for _ in 0..400 {
        let v = sample_discrete_gaussian_lattice(&basis, &center, 1.0, &mut || rng.next_u64())
            .expect("must not hang or fail");
        assert!(contains(&basis, &v));
        assert_eq!(v[1], BigInt::zero());
        if v[0].is_zero() {
            count_0 += 1;
        } else if v[0] == BigInt::from(200) {
            count_200 += 1;
        } else {
            panic!("unexpected sample x = {}", v[0]);
        }
    }
    assert!(count_0 > 140 && count_200 > 140, "expected ~50/50 split: 0={count_0}, 200={count_200}");

    // 1D exact symmetry check at sigma = 0.005, c = 0.5
    let mut z0 = 0usize;
    let mut z1 = 0usize;
    for _ in 0..400 {
        let x = sample_discrete_gaussian_z(0.5, 0.005, &mut || rng.next_u64());
        if x.is_zero() {
            z0 += 1;
        } else if x.is_one() {
            z1 += 1;
        } else {
            panic!("unexpected 1D sample {x}");
        }
    }
    assert!(z0 > 140 && z1 > 140, "expected ~50/50 split: 0={z0}, 1={z1}");
}

#[test]
fn sampling_large_sigma_no_truncation_exact_dz_moments_and_validation() {
    let mut rng = SplitMix64::new(0x9999);
    // No 1e12 truncation for sigma = 1e15
    let basis_1d = vec![vec![BigInt::one()]];
    let mut max_abs = 0.0f64;
    for _ in 0..50 {
        let v = sample_discrete_gaussian_lattice(&basis_1d, &[BigInt::zero()], 1e15, &mut || rng.next_u64())
            .expect("sigma=1e15 must succeed");
        max_abs = max_abs.max(v[0].abs().to_f64().unwrap());
    }
    assert!(
        max_abs > 1e14,
        "sigma=1e15 was truncated (max|v| = {max_abs}, expected >> 1e12)"
    );

    // Arbitrary-width BigInt path: sigma = 1e20 completes cleanly without overflow
    let v_big = sample_discrete_gaussian_lattice(&basis_1d, &[BigInt::zero()], 1e20, &mut || rng.next_u64())
        .expect("sigma=1e20 must succeed");
    assert!(v_big[0].abs().to_f64().unwrap() < 14.0 * 1e20 + 10.0);

    // Exact D_{Z, 0.5} distribution check: Pr[X = 0] ≈ 0.78657 (NOT rounded normal 0.68269)
    let n_draws = 10_000usize;
    let mut zeros = 0usize;
    for _ in 0..n_draws {
        if sample_discrete_gaussian_z(0.0, 0.5, &mut || rng.next_u64()).is_zero() {
            zeros += 1;
        }
    }
    let p0 = zeros as f64 / n_draws as f64;
    assert!((p0 - 0.78657).abs() < 0.02, "D_{{Z,0.5}} P(0) = {p0}, expected ~0.7866");

    // Invalid sigma rejected cleanly
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(
            sample_discrete_gaussian_lattice(&basis_1d, &[BigInt::zero()], bad, &mut || rng.next_u64()).is_err(),
            "sigma={bad} must be rejected"
        );
    }

    // GPV08 smoothing helper sanity check (eta_{1e-12}(Z) ≈ 3.00, eta_{2^-100}(Z) ≈ 4.72)
    let b_200 = vec![vec![BigInt::from(200)]];
    assert!(gpv_smoothing_param_z(1e-12) > 3.0);
    assert!(gpv_smoothing_param_z(2.0f64.powi(-100)) > 4.5);
    assert!(!satisfies_gpv_smoothing(&b_200, 1.0, 1e-12));
    assert!(satisfies_gpv_smoothing(&b_200, 2000.0, 1e-12));
}

// ===========================================================================
// 4. enum_svp.rs & bkz.rs (DEEP-LAT-09): log2 GSO norms & budget_hit
// ===========================================================================

#[test]
fn enum_svp_cvp_and_bkz_handle_2pow600_and_2pow1200_without_abort() {
    let big_600: BigInt = BigInt::one() << 600;
    let big_1200: BigInt = BigInt::one() << 1200;

    // DEEP-LAT-09 SVP repro: true SVP is [0, 0, -38, 67, 0] with norm_sq = 5933 < 10000
    let l_big = vec![
        vec![100, 0, 0, 0, 0],
        vec![50, 87, 0, 0, 0],
        vec![50, 43, 76, 0, 0],
        vec![50, 43, 38, 67, 0],
        vec![0, 0, 0, 0, 0],
    ]
    .into_iter()
    .enumerate()
    .map(|(i, r)| {
        let mut row: Vec<BigInt> = r.into_iter().map(BigInt::from).collect();
        if i == 4 {
            row[4] = big_600.clone();
        }
        row
    })
    .collect::<Vec<_>>();

    let (sv, sv_hit) = svp_enum(&l_big, 50_000);
    assert!(!sv_hit, "SVP with 2^600 orthogonal row must finish cleanly");
    let sv = sv.expect("SVP must return a vector");
    assert_eq!(vec_norm_sq(&sv), BigInt::from(5933));
    assert!(contains(&l_big, &sv));

    // BKZ on the same basis must also succeed cleanly and keep unimodularity
    let (b_bkz, u_bkz, bkz_hit) = bkz_reduce_with_transform(&l_big, 5, 4, 50_000);
    assert!(!bkz_hit);
    assert_eq!(mat_mul_bigint(&u_bkz, &l_big), b_bkz);
    assert_eq!(det_bigint(&u_bkz).abs(), BigInt::one());
    assert!(vec_norm_sq(&b_bkz[0]) <= BigInt::from(5933));

    // CVP with huge out-of-span target component (2^600 and 2^1200)
    let rect = vec![
        vec![BigInt::from(10), BigInt::zero(), BigInt::zero()],
        vec![BigInt::zero(), BigInt::from(10), BigInt::zero()],
    ];
    for ortho in [big_600, big_1200] {
        let target = vec![BigInt::from(6), BigInt::from(4), ortho];
        let (cv, cv_hit) = cvp_enum(&rect, &target, 50_000);
        assert!(!cv_hit, "CVP with huge orthogonal target component must not abort");
        assert_eq!(cv, Some(vec![BigInt::from(10), BigInt::zero(), BigInt::zero()]));
    }

    // Tight node budget must propagate budget_hit = true
    let (_, tight_hit) = svp_enum(&l_big, 1);
    assert!(tight_hit, "max_nodes=1 must report budget_hit=true");
}

// ===========================================================================
// 5. constructions.rs (R2-SLV-07): full-rank knapsack_lattice
// ===========================================================================

#[test]
fn knapsack_lattice_is_always_full_rank_and_recovers_balanced_subset_sum() {
    // Balanced instance: sum([1, 2, 3, 4]) = 10 = 2 * 5
    let w_bal: Vec<BigInt> = [1, 2, 3, 4].into_iter().map(BigInt::from).collect();
    let s_bal = BigInt::from(5);
    let b_bal = knapsack_lattice(&w_bal, &s_bal).expect("balanced knapsack must succeed");
    assert_eq!(lattice_rank(&b_bal), 5);
    assert!(is_full_rank(&b_bal));
    assert!(det_sq(&b_bal).is_positive());
    let (dual_rows, denom) = dual_scaled(&b_bal);
    assert!(!dual_rows.is_empty() && denom.is_positive());

    let (red_bal, u_bal, hit) = lll_reduce_with_transform_budget(&b_bal, 0.99, 200_000);
    assert!(!hit);
    assert_eq!(mat_mul_bigint(&u_bal, &b_bal), red_bal);
    let found = red_bal.iter().any(|row| {
        if !row[4].is_zero() || !row[0..4].iter().all(|x| x.abs().is_one()) {
            return false;
        }
        let s: BigInt = w_bal
            .iter()
            .zip(&row[0..4])
            .filter(|&(_, b)| b.is_positive())
            .map(|(w, _)| w)
            .sum();
        s == s_bal
    });
    assert!(found, "LLL on balanced knapsack lattice must recover valid subset sum");

    // Degenerate all-zero balanced instance: [0, 0], target = 0
    let b_zero = knapsack_lattice(&[BigInt::zero(), BigInt::zero()], &BigInt::zero())
        .expect("zero knapsack must succeed");
    assert_eq!(lattice_rank(&b_zero), 3);
    assert!(is_full_rank(&b_zero));
    assert!(det_sq(&b_zero).is_positive());
    assert!(!dual_scaled(&b_zero).0.is_empty());

    // Non-balanced instance stays square (n+1) x (n+1) and full-rank
    let w_nb: Vec<BigInt> = [3, 7, 11, 23, 47].into_iter().map(BigInt::from).collect();
    let b_nb = knapsack_lattice(&w_nb, &BigInt::from(61)).expect("non-balanced knapsack");
    assert_eq!(b_nb.len(), 6);
    assert_eq!(b_nb[0].len(), 6);
    assert!(is_full_rank(&b_nb));
    assert!(det_sq(&b_nb).is_positive());
}

// ===========================================================================
// 6. hnp.rs (AUD-LAT-68): heterogeneous per-sample MSB bits & d=0 verification
// ===========================================================================

#[test]
fn hnp_handles_heterogeneous_msb_widths_and_d_zero_without_fp() {
    let n = bi("0xffffffffffffffffffffffffffffff61"); // 128-bit prime
    let secret_d = bi("0x123456789abcdef0fedcba9876543211");
    let n_bits = n.bits() as usize;
    let widths = [4usize, 12, 6, 16, 8, 14, 5, 11, 10, 15, 7, 13, 9, 12, 6, 16, 8, 14, 10, 12, 8, 15, 9, 13];
    let mut rng = SplitMix64::new(0x6868_6868);

    let mut samples = Vec::new();
    for &l in &widths {
        let r = mod_norm(&BigInt::from(rng.next_u128()), &n);
        let h = mod_norm(&BigInt::from(rng.next_u128()), &n);
        let k_low_bits = n_bits - l;
        let mask = (BigInt::one() << k_low_bits) - BigInt::one();
        let msb_val = BigInt::from(rng.next_u64() % (1u64 << l));
        let k_cand = (&msb_val << k_low_bits) | (BigInt::from(rng.next_u128()) & &mask);
        let k = if k_cand >= n || k_cand.is_zero() {
            (&msb_val << k_low_bits) | BigInt::one()
        } else {
            k_cand
        };
        if (&k >> k_low_bits) != msb_val || k >= n {
            continue;
        }
        let s = mod_norm(&(mod_inv(&k, &n) * (&h + &r * &secret_d)), &n);
        samples.push(HnpSample {
            r,
            s,
            h,
            known_msb_bits: l,
            known_msb_val: msb_val,
        });
    }

    let recovered = solve_hnp_lattice(&n, &samples, Some(&|cand| cand == &secret_d));
    assert_eq!(recovered, Some(secret_d.clone()));

    // Wrong verifier must reject the candidate (0 FP)
    let rejected = solve_hnp_lattice(&n, &samples, Some(&|cand| cand == &(BigInt::from(999u32))));
    assert_eq!(rejected, None);

    // Mathematically valid d = 0: verify_candidate must NOT be bypassed by a d==0 pre-veto!
    let mut zero_samples = Vec::new();
    for &l in &widths[..16] {
        let r = mod_norm(&BigInt::from(rng.next_u128()), &n);
        let k_low_bits = n_bits - l;
        let mask = (BigInt::one() << k_low_bits) - BigInt::one();
        let k = (BigInt::from(rng.next_u128()) & &mask) | BigInt::one();
        let s = mod_norm(&(BigInt::from(rng.next_u128()) | BigInt::one()), &n);
        let h = mod_norm(&(&s * &k), &n); // satisfies s*k == h + r*0 (mod n)
        zero_samples.push(HnpSample {
            r,
            s,
            h,
            known_msb_bits: l,
            known_msb_val: BigInt::zero(),
        });
    }
    let d_zero = solve_hnp_lattice(&n, &zero_samples, Some(&|cand| cand.is_zero()));
    assert_eq!(d_zero, Some(BigInt::zero()));
    // If caller policy rejects d == 0, callback vetoes it cleanly (0 FP)
    assert_eq!(
        solve_hnp_lattice(&n, &zero_samples, Some(&|cand| !cand.is_zero())),
        None
    );
}

// ===========================================================================
// 7. rsa_audit.rs (R2-SLV-04, R2-SLV-09): ROCA & Coppersmith x_bound == 0
// ===========================================================================

#[test]
fn roca_fingerprint_covers_full_order_and_large_moduli_with_zero_fp() {
    let primes = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    let mut m = BigInt::one();
    for p in primes {
        m *= BigInt::from(p);
    }
    let g = BigInt::from(65537u64);

    // Exponents beyond the old 500_000 cap (up to ord_M(65537) - 1 = 637_559) at 512, 1024, 2048 bits
    for (bits, a) in [(512usize, 550_000u64), (1024, 637_559), (2048, 600_000)] {
        let rem = g.modpow(&BigInt::from(a), &m);
        let k = (BigInt::one() << (bits - 1)) / &m + BigInt::from(17u64);
        let n = k * &m + rem;
        assert!(
            roca_fingerprint(&n),
            "roca_fingerprint missed {bits}-bit modulus with a={a}"
        );
    }

    // Exact provided 512-bit and 1024-bit semiprime ROCA moduli
    let roca_512 = bi(
        "0x40000000000000000000000000000000000000000000000aa6049d5577f7da8e\
         000000000000000000000000000000460cf969c8fcaaef4dd239c8966c30d8fb",
    );
    let roca_1024 = bi(
        "0x4000000000000000000000000000000000000000000000000000000000000000\
         00000000000000000000000000000000000000000000000b08286b337def2f15\
         0000000000000000000000000000000000000000000000000000000000000000\
         00000000000000000000000000000057b523660970d824c0a6fca841daad27a9",
    );
    assert!(roca_fingerprint(&roca_512));
    assert!(roca_fingerprint(&roca_1024));

    // Zero-FP checks on genuine random 1024-bit RSA modulus and random odd integers
    let rand_1024 = bi(
        "0x65164c3bd96a50e3ac38b1ed9edecabd3d724920d011b6ac8fbbc8e6499ef9fa\
         2b4404705e83cf89fd02a0548d011c2ef56e1e0d212ccea06547345bed10598a\
         8a6146cd8132d9e11bf82abcd025da9debf64df37e8c941c11353750338f4276\
         817d7377d4e875c1b273f20716a5650c4759ffdadbc9578cc78236aeb2f6313d",
    );
    assert!(!roca_fingerprint(&rand_1024));
    assert!(!roca_fingerprint(&BigInt::from(2u32)));
    assert!(!roca_fingerprint(&BigInt::from(15u32)));
    let mut rng = SplitMix64::new(0x1234_5678);
    for _ in 0..500 {
        let cand = (BigInt::one() << 1023) | (rng.next_bigint_bits(1022) | BigInt::one());
        assert!(!roca_fingerprint(&cand));
    }
}

#[test]
fn coppersmith_x_bound_zero_catches_exact_zero_root_and_rejects_nonzero() {
    let p = BigInt::from(1000003u64);
    let q = BigInt::from(1000033u64);
    let n = &p * &q;
    let zero = BigInt::zero();

    // f(x) = x^2 + 3x + 0 -> f(0) == 0 (mod n)
    assert_eq!(
        coppersmith_small_root(&n, &[zero.clone(), BigInt::from(3), BigInt::one()], &zero, 2),
        vec![zero.clone()]
    );
    // f(x) = x^2 + 3x + 5 -> f(0) == 5 != 0 (mod n)
    assert!(
        coppersmith_small_root(&n, &[BigInt::from(5), BigInt::from(3), BigInt::one()], &zero, 2)
            .is_empty()
    );
    // Factor roots: f(x) = x + p -> gcd(p, n) = p > 1
    assert_eq!(
        coppersmith_factor_roots(&n, &[p.clone(), BigInt::one()], &zero, 2, 1),
        vec![zero.clone()]
    );
    // Factor roots: f(x) = x + 7 -> gcd(7, n) = 1
    assert!(
        coppersmith_factor_roots(&n, &[BigInt::from(7), BigInt::one()], &zero, 2, 1).is_empty()
    );
}

// ===========================================================================
// 8. Wave W4 Red-Team: Bug #7, #8, #14 (bounded LLL/BD/Coppersmith, huge sigma)
// ===========================================================================

#[test]
fn w4_rt_bug07_boneh_durfee_honors_ops_and_deadline_on_safe_large_e() {
    use std::time::{Duration, Instant};
    // 256-bit and 512-bit safe RSA moduli with large e (~N)
    let n256 = bi("0xb396adc5a2533fa91f4209f54af3a2ac1cd1bc5dcb817d8f460b6f7c3595b535");
    let e256 = bi("0x8123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdf1");
    let n512 = bi(
        "0x9f18c6c6f3c2c277a964e52d0503378f0b17ddb4cdad7cb2bd517fc1c86d668d\
         887027595873817f6038646438c3ce71ccbf98c80e319110faabe894b11027b1",
    );
    let e512 = bi(
        "0x7fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321\
         0fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654323",
    );

    // Tight ops cap (above initial lattice estimate, below full LLL completion)
    // must enter lll_reduce_hp and abort there while strictly consuming ops.
    let mut ops_small = 100_000u64;
    let t0 = Instant::now();
    assert_eq!(
        boneh_durfee_factor(&n256, &e256, 0.27, 6, 2, &mut ops_small),
        None
    );
    assert!(ops_small < 100_000, "ops_small must be decremented inside lll_reduce_hp");
    assert!(t0.elapsed() < Duration::from_secs(5), "safe 256-bit BD took {:?}", t0.elapsed());

    // Deadline cap aborts cleanly well under 5s even with huge ops budget.
    for (label, n, e) in [("256b", &n256, &e256), ("512b", &n512, &e512)] {
        let mut ops = 500_000_000u64;
        let dl = Instant::now() + Duration::from_millis(400);
        let start = Instant::now();
        assert_eq!(
            boneh_durfee_factor_with_deadline(n, e, 0.275, 7, 3, &mut ops, Some(dl)),
            None
        );
        let elapsed = start.elapsed();
        assert!(elapsed < Duration::from_secs(5), "safe {label} BD took {elapsed:?}");
        assert!(ops < 500_000_000, "ops must be accounted for {label}");
    }
}

#[test]
fn w4_rt_bug08_coppersmith_and_lll_honor_ops_and_deadline() {
    use std::time::{Duration, Instant};
    // 768-bit modulus (product of three 256-bit moduli) with unplanted monic cubic.
    let n = bi(
        "0x9f18c6c6f3c2c277a964e52d0503378f0b17ddb4cdad7cb2bd517fc1c86d668d\
         887027595873817f6038646438c3ce71ccbf98c80e319110faabe894b11027b1\
         123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef1",
    );
    let c0 = bi(
        "0x3141592653589793238462643383279502884197169399375105820974944592\
         3078164062862089986280348253421170679821480865132823066470938446",
    );
    let c1 = bi("0x2718281828459045235360287471352662497757247093699959574966967627");
    let c2 = bi("0x1618033988749894848204586834365638117720309179805762862135448622");
    let coeffs = [c0, c1, c2, BigInt::one()];
    let x_bound = BigInt::one() << 180usize;

    let mut ops = 500_000u64;
    let dl = Instant::now() + Duration::from_millis(400);
    let start = Instant::now();
    let roots = coppersmith_small_root_with_budget(&n, &coeffs, &x_bound, 4, 20_000, &mut ops, Some(dl));
    let elapsed = start.elapsed();
    assert!(roots.is_empty());
    assert!(ops < 500_000);
    assert!(elapsed < Duration::from_secs(5), "unplanted Coppersmith took {elapsed:?}");

    // Direct deadline abort on lll_reduce_with_transform_budget_deadline returns budget_hit=true.
    let basis = vec![
        vec![BigInt::one() << 300usize, BigInt::from(3u32), BigInt::from(5u32)],
        vec![BigInt::from(7u32), BigInt::one() << 300usize, BigInt::from(11u32)],
        vec![BigInt::from(13u32), BigInt::from(17u32), BigInt::one() << 300usize],
    ];
    let mut tiny_ops = 0u64;
    let (_, _, hit) = lll_reduce_with_transform_budget_deadline(&basis, 0.99, 10_000, &mut tiny_ops, None);
    assert!(hit, "zero ops budget must report budget_hit=true");
}

#[test]
fn w4_rt_bug14_discrete_gaussian_extreme_sigma_no_point_mass_collapse() {
    let mut rng = SplitMix64::new(0x1414_1414);
    let mut samples = Vec::with_capacity(32);
    for _ in 0..32 {
        samples.push(sample_discrete_gaussian_z(0.5, 1e308, &mut || rng.next_u64()));
    }
    let first = &samples[0];
    assert!(
        samples.iter().any(|s| s != first),
        "sample_discrete_gaussian_z(0.5, 1e308) collapsed to constant {first}"
    );
    let max_bits = samples.iter().map(|s| s.bits()).max().unwrap_or(0);
    assert!(
        max_bits >= 1000,
        "expected ~1023-bit spread for sigma=1e308, got max_bits={max_bits}"
    );
    // Also verify f64::MAX stays finite/non-degenerate (zero clipping crash).
    let mut rng2 = SplitMix64::new(0x2828_2828);
    let s_max: Vec<BigInt> = (0..16)
        .map(|_| sample_discrete_gaussian_z(0.0, f64::MAX, &mut || rng2.next_u64()))
        .collect();
    assert!(s_max.iter().any(|s| s != &s_max[0]));

    // Skewed 2D integer lattice with det = -1 and ||b0|| ≈ 1e20 => ||b*_1|| ≈ 1e-20:
    //  - At sigma = 1e288, sigma_i ≈ 1e308 (finite, > f64::MAX / 14) -> must NOT collapse to point mass.
    //  - At sigma = 1e295, sigma_i overflows f64 -> must fail closed with Err.
    let big = BigInt::from(10u64).pow(20);
    let skewed = vec![
        vec![big.clone(), BigInt::one()],
        vec![&big + BigInt::one(), BigInt::one()],
    ];
    let center = vec![BigInt::zero(), BigInt::zero()];
    let mut rng3 = SplitMix64::new(0x3636_3636);
    let lat_samples: Vec<Vec<BigInt>> = (0..16)
        .map(|_| {
            sample_discrete_gaussian_lattice(&skewed, &center, 1e288, &mut || rng3.next_u64())
                .expect("finite sigma_i ~ 1e308 must succeed without collapse")
        })
        .collect();
    assert!(
        lat_samples.iter().any(|v| v != &lat_samples[0]),
        "sample_discrete_gaussian_lattice collapsed to point mass at sigma_i ~ 1e308"
    );
    assert!(
        sample_discrete_gaussian_lattice(&skewed, &center, 1e295, &mut || rng3.next_u64()).is_err(),
        "overflowing sigma_i must return Err rather than silently collapsing"
    );
}

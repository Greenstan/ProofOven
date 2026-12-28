use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_lattice::{
    babai_nearest_plane, babai_rounding, bkz_reduce_with_transform, contains, covolume, cvp_enum,
    det_bigint, det_sq, dual_scaled, gaussian_heuristic, gram_schmidt, hnf, hnp_lattice,
    is_full_rank, kannan_embedding, knapsack_lattice, lattice_rank, lattices_equal,
    lll_reduce_with_transform, lll_reduce_with_transform_budget, log2_covolume, mat_mul_bigint,
    ntru_lattice, orthogonality_defect, q_ary_image, q_ary_perp, root_hermite_factor,
    sample_discrete_gaussian_lattice, sample_discrete_gaussian_z, svp_enum, vec_norm_sq,
    verify_lovasz,
};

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
    fn next_bigint_bits(&mut self, bits: usize) -> BigInt {
        let mut acc = BigInt::zero();
        let mut remaining = bits;
        while remaining > 0 {
            let take = remaining.min(64);
            let word = if take == 64 {
                self.next_u64()
            } else {
                self.next_u64() & ((1u64 << take) - 1)
            };
            acc = (acc << take) | BigInt::from(word);
            remaining -= take;
        }
        acc
    }
    fn next_signed_bigint_bits(&mut self, bits: usize) -> BigInt {
        let mag = self.next_bigint_bits(bits);
        if (self.next_u64() & 1) == 1 { -mag } else { mag }
    }
}

fn transpose(m: &[Vec<BigInt>]) -> Vec<Vec<BigInt>> {
    if m.is_empty() {
        return Vec::new();
    }
    let rows = m.len();
    let cols = m[0].len();
    let mut t = vec![vec![BigInt::zero(); rows]; cols];
    for i in 0..rows {
        for j in 0..cols {
            t[j][i] = m[i][j].clone();
        }
    }
    t
}

/// Build a random unimodular `n x n` matrix via elementary row operations (shear + swaps).
fn random_unimodular(n: usize, steps: usize, rng: &mut SplitMix64) -> Vec<Vec<BigInt>> {
    let mut u: Vec<Vec<BigInt>> = (0..n)
        .map(|i| {
            let mut r = vec![BigInt::zero(); n];
            r[i] = BigInt::one();
            r
        })
        .collect();
    if n <= 1 {
        return u;
    }
    for _ in 0..steps {
        let i = (rng.next_u64() as usize) % n;
        let mut j = (rng.next_u64() as usize) % (n - 1);
        if j >= i {
            j += 1;
        }
        let coeff = BigInt::from(((rng.next_u64() % 7) as i64) - 3);
        if !coeff.is_zero() {
            let row_j = u[j].clone();
            for l in 0..n {
                u[i][l] += &coeff * &row_j[l];
            }
        }
        if (rng.next_u64() & 3) == 0 {
            u.swap(i, j);
        }
    }
    u
}

fn assert_canonical_hnf(h: &[Vec<BigInt>]) {
    let mut prev_piv: Option<usize> = None;
    for (i, row) in h.iter().enumerate() {
        let p = row
            .iter()
            .position(|x| !x.is_zero())
            .expect("HNF must not contain zero rows");
        if let Some(pp) = prev_piv {
            assert!(p > pp, "HNF pivot columns must be strictly increasing");
        }
        prev_piv = Some(p);
        assert!(row[p].is_positive(), "HNF pivot must be strictly positive");
        for above in &h[0..i] {
            assert!(
                !above[p].is_negative() && above[p] < row[p],
                "HNF above-pivot entry {} not in [0, {})",
                above[p],
                row[p]
            );
        }
    }
}

#[test]
fn unimodularity_and_hnf_invariance_across_dims_and_bitwidths() {
    let mut rng = SplitMix64::new(0x1234_5678_9abc_def0);
    // Test dims 2..=40 and 8..=1024-bit bases
    let configs: &[(usize, usize, bool)] = &[
        (2, 8, true),
        (3, 16, true),
        (5, 32, true),
        (8, 64, true),
        (12, 128, true),
        (16, 256, true),
        (24, 64, true),
        (40, 32, false),  // BKZ on dim 40 with small block tested below
        (6, 512, true),
        (4, 1024, true),
    ];

    for &(n, bits, run_bkz) in configs {
        // Construct full-rank basis: diagonal with `bits`-bit entries + random upper noise, then unimodularly scrambled
        let mut base = vec![vec![BigInt::zero(); n]; n];
        for i in 0..n {
            base[i][i] = rng.next_bigint_bits(bits) | BigInt::one();
            for j in (i + 1)..n {
                base[i][j] = rng.next_signed_bigint_bits(bits.min(32));
            }
        }
        let u_scramble = random_unimodular(n, n * 3, &mut rng);
        assert_eq!(det_bigint(&u_scramble).abs(), BigInt::one());
        let basis = mat_mul_bigint(&u_scramble, &base);

        // LLL with transform
        let (b_lll, u_lll, lll_hit) = lll_reduce_with_transform_budget(&basis, 0.99, 200_000);
        assert!(!lll_hit, "LLL hit budget for n={n}, bits={bits}");
        assert_eq!(
            mat_mul_bigint(&u_lll, &basis),
            b_lll,
            "U_lll * B != B_lll for n={n}, bits={bits}"
        );
        assert_eq!(
            det_bigint(&u_lll).abs(),
            BigInt::one(),
            "|det(U_lll)| != 1 for n={n}, bits={bits}"
        );
        assert!(
            verify_lovasz(&b_lll, 0.99),
            "verify_lovasz failed for n={n}, bits={bits}"
        );

        // HNF invariance across B, U*B, B_lll
        let h_base = hnf(&base);
        let h_basis = hnf(&basis);
        let h_lll = hnf(&b_lll);
        assert_canonical_hnf(&h_basis);
        assert_eq!(h_base, h_basis, "HNF(base) != HNF(U*base) for n={n}");
        assert_eq!(h_basis, h_lll, "HNF(B) != HNF(B_lll) for n={n}");
        assert!(lattices_equal(&basis, &b_lll));
        assert!(is_full_rank(&b_lll));
        assert_eq!(lattice_rank(&b_lll), n);

        // BKZ with transform
        if run_bkz {
            let beta = n.clamp(3, 10);
            let (b_bkz, u_bkz, _) = bkz_reduce_with_transform(&basis, beta, 3, 25_000);
            assert_eq!(
                mat_mul_bigint(&u_bkz, &basis),
                b_bkz,
                "U_bkz * B != B_bkz for n={n}, bits={bits}"
            );
            assert_eq!(
                det_bigint(&u_bkz).abs(),
                BigInt::one(),
                "|det(U_bkz)| != 1 for n={n}, bits={bits}"
            );
            assert_eq!(
                hnf(&b_bkz),
                h_basis,
                "HNF(B_bkz) != HNF(B) for n={n}, bits={bits}"
            );
        }
    }

    // Dim 40 BKZ unimodularity test with moderate block size
    let n = 40;
    let mut b40 = vec![vec![BigInt::zero(); n]; n];
    for i in 0..n {
        b40[i][i] = BigInt::from(7 + (i % 5) as i64);
        if i + 1 < n {
            b40[i][i + 1] = BigInt::from(3);
        }
    }
    let u40_scr = random_unimodular(n, 40, &mut rng);
    let b40_scr = mat_mul_bigint(&u40_scr, &b40);
    let (b40_bkz, u40_bkz, _) = bkz_reduce_with_transform(&b40_scr, 6, 2, 10_000);
    assert_eq!(mat_mul_bigint(&u40_bkz, &b40_scr), b40_bkz);
    assert_eq!(det_bigint(&u40_bkz).abs(), BigInt::one());
    assert!(lattices_equal(&b40_scr, &b40_bkz));
}

#[test]
fn classical_root_lattices_a2_d4_e8_ground_truth() {
    let mut rng = SplitMix64::new(0xfeed_face_cafe_babe);

    // 1. A_2 in R^3: det_sq == 3, shortest vector norm_sq == 2
    let a2 = vec![
        vec![BigInt::from(1), BigInt::from(-1), BigInt::from(0)],
        vec![BigInt::from(0), BigInt::from(1), BigInt::from(-1)],
    ];
    let u2 = random_unimodular(2, 10, &mut rng);
    let a2_scr = mat_mul_bigint(&u2, &a2);
    assert_eq!(det_sq(&a2_scr), BigInt::from(3));
    assert!((covolume(&a2_scr) - 3.0f64.sqrt()).abs() < 1e-12);
    let (sv_a2, hit_a2) = svp_enum(&a2_scr, 50_000);
    assert!(!hit_a2);
    let sv_a2 = sv_a2.expect("A_2 must have a shortest vector");
    assert_eq!(vec_norm_sq(&sv_a2), BigInt::from(2));
    assert!(contains(&a2_scr, &sv_a2));

    // 2. D_4 in R^4: det_sq == 4, shortest vector norm_sq == 2
    let d4 = vec![
        vec![BigInt::from(2), BigInt::from(0), BigInt::from(0), BigInt::from(0)],
        vec![BigInt::from(1), BigInt::from(1), BigInt::from(0), BigInt::from(0)],
        vec![BigInt::from(1), BigInt::from(0), BigInt::from(1), BigInt::from(0)],
        vec![BigInt::from(1), BigInt::from(0), BigInt::from(0), BigInt::from(1)],
    ];
    let u4 = random_unimodular(4, 20, &mut rng);
    let d4_scr = mat_mul_bigint(&u4, &d4);
    assert_eq!(det_sq(&d4_scr), BigInt::from(4));
    assert!((covolume(&d4_scr) - 2.0).abs() < 1e-12);
    let (sv_d4, hit_d4) = svp_enum(&d4_scr, 50_000);
    assert!(!hit_d4);
    let sv_d4 = sv_d4.expect("D_4 must have a shortest vector");
    assert_eq!(vec_norm_sq(&sv_d4), BigInt::from(2));
    assert!(contains(&d4_scr, &sv_d4));
    // Non-member check: odd sum vector [1, 0, 0, 0] is NOT in D_4
    assert!(!contains(
        &d4_scr,
        &[BigInt::from(1), BigInt::from(0), BigInt::from(0), BigInt::from(0)]
    ));

    // 3. E_8 scaled by 2 (integer basis of 2*E_8):
    //    det_sq == 2^16 = 65536 (so E_8 is unimodular),
    //    shortest vector norm_sq == 8 (corresponding to norm_sq == 2 in E_8),
    //    self-dual up to scaling by 4: dual_scaled returns scale_denom == 4 and spans 2*E_8!
    let e8_2 = vec![
        vec![4, 0, 0, 0, 0, 0, 0, 0],
        vec![-2, 2, 0, 0, 0, 0, 0, 0],
        vec![0, -2, 2, 0, 0, 0, 0, 0],
        vec![0, 0, -2, 2, 0, 0, 0, 0],
        vec![0, 0, 0, -2, 2, 0, 0, 0],
        vec![0, 0, 0, 0, -2, 2, 0, 0],
        vec![0, 0, 0, 0, 0, -2, 2, 0],
        vec![1, 1, 1, 1, 1, 1, 1, 1],
    ]
    .into_iter()
    .map(|r| r.into_iter().map(BigInt::from).collect::<Vec<_>>())
    .collect::<Vec<_>>();

    let u8 = random_unimodular(8, 30, &mut rng);
    let e8_scr = mat_mul_bigint(&u8, &e8_2);

    assert_eq!(det_sq(&e8_scr), BigInt::from(1u64 << 16));
    assert!((covolume(&e8_scr) - 256.0).abs() < 1e-9);

    let (sv_e8, hit_e8) = svp_enum(&e8_scr, 100_000);
    assert!(!hit_e8);
    let sv_e8 = sv_e8.expect("E_8 must have a shortest vector");
    assert_eq!(vec_norm_sq(&sv_e8), BigInt::from(8));
    assert!(contains(&e8_scr, &sv_e8));
    // All-ones vector is in 2*E_8; [2, 0, ..., 0] has sum 2 != 0 mod 4 so NOT in 2*E_8
    assert!(contains(&e8_scr, &vec![BigInt::from(1); 8]));
    assert!(!contains(
        &e8_scr,
        &[2, 0, 0, 0, 0, 0, 0, 0]
            .into_iter()
            .map(BigInt::from)
            .collect::<Vec<_>>()
    ));

    // Exact dual check: dual_rows * B^T == scale_denom * I_8
    let (dual_rows, scale_denom) = dual_scaled(&e8_scr);
    assert_eq!(scale_denom, BigInt::from(4));
    let prod = mat_mul_bigint(&dual_rows, &transpose(&e8_scr));
    for i in 0..8 {
        for j in 0..8 {
            let expected = if i == j { scale_denom.clone() } else { BigInt::zero() };
            assert_eq!(prod[i][j], expected);
        }
    }
    assert!(
        lattices_equal(&dual_rows, &e8_2),
        "4 * (2*E_8)^* must equal 2*E_8 (self-duality of E_8)"
    );

    // Geometry metrics sanity checks on LLL-reduced E_8
    let (e8_red, _) = lll_reduce_with_transform(&e8_scr, 0.99);
    let gh = gaussian_heuristic(&e8_red);
    let rhf = root_hermite_factor(&e8_red);
    let od = orthogonality_defect(&e8_red);
    assert!(gh.is_finite() && gh > 1.0 && gh < 5.0, "gh = {gh}");
    assert!(rhf.is_finite() && rhf >= 0.9 && rhf < 1.2, "rhf = {rhf}");
    // For E_8, minimal possible orthogonality defect is (sqrt(2))^8 / 1 = 16.0
    assert!(od.is_finite() && od >= 16.0 - 1e-9 && od <= 32.0, "od = {od}");
}

#[test]
fn rectangular_3x5_lattice_and_1d_generating_set() {
    // 1D rank-deficient generating set [[6], [10]] -> HNF [[2]]
    let g1d = vec![vec![BigInt::from(6)], vec![BigInt::from(10)]];
    let h1d = hnf(&g1d);
    assert_eq!(h1d, vec![vec![BigInt::from(2)]]);
    assert_eq!(lattice_rank(&g1d), 1);
    assert!(!is_full_rank(&g1d));
    assert!(contains(&g1d, &[BigInt::from(-14)]));
    assert!(!contains(&g1d, &[BigInt::from(7)]));

    // Rectangular 3 x 5 full-row-rank lattice
    let rect: Vec<Vec<BigInt>> = vec![
        vec![2, 1, 0, -1, 3],
        vec![0, 3, 2, 1, -1],
        vec![1, -1, 4, 2, 0],
    ]
    .into_iter()
    .map(|r| r.into_iter().map(BigInt::from).collect())
    .collect();

    assert_eq!(lattice_rank(&rect), 3);
    assert!(is_full_rank(&rect));
    let h_rect = hnf(&rect);
    assert_canonical_hnf(&h_rect);
    assert_eq!(h_rect.len(), 3);

    // Exact det_sq = det(B * B^T)
    let g_rect = mat_mul_bigint(&rect, &transpose(&rect));
    assert_eq!(det_sq(&rect), det_bigint(&g_rect));
    assert!(det_sq(&rect).is_positive());

    // Exact membership: v = 2*b0 - 3*b1 + 5*b2 is in L; v + e_0 is not
    let v_in: Vec<BigInt> = (0..5)
        .map(|j| &rect[0][j] * 2 - &rect[1][j] * 3 + &rect[2][j] * 5)
        .collect();
    assert!(contains(&rect, &v_in));
    assert!(contains(&rect, &vec![BigInt::zero(); 5]));
    let mut v_out = v_in.clone();
    v_out[0] += BigInt::one();
    assert!(!contains(&rect, &v_out));

    // Exact CVP enumeration on rectangular 3 x 5 lattice:
    // Perturb v_in slightly (including orthogonal component) and verify cvp_enum finds v_in
    let target: Vec<BigInt> = vec![
        &v_in[0] + 1,
        v_in[1].clone(),
        &v_in[2] - 1,
        v_in[3].clone(),
        v_in[4].clone(),
    ];
    let (closest, hit) = cvp_enum(&rect, &target, 100_000);
    assert!(!hit);
    let closest = closest.expect("cvp_enum must return a closest vector");
    assert!(contains(&rect, &closest));
    let best_d2 = vec_norm_sq(
        &closest
            .iter()
            .zip(&target)
            .map(|(a, b)| a - b)
            .collect::<Vec<_>>(),
    );
    let vin_d2 = vec_norm_sq(
        &v_in
            .iter()
            .zip(&target)
            .map(|(a, b)| a - b)
            .collect::<Vec<_>>(),
    );
    assert!(best_d2 <= vin_d2, "cvp_enum distance {best_d2} > {vin_d2}");

    // Babai nearest plane and Babai rounding also produce valid lattice points
    let (rect_red, _) = lll_reduce_with_transform(&rect, 0.99);
    let bp = babai_nearest_plane(&rect_red, &target);
    let br = babai_rounding(&rect_red, &target);
    assert!(contains(&rect, &bp));
    assert!(contains(&rect, &br));

    // Exact dual_scaled on rectangular 3 x 5 lattice: dual_rows * B^T == scale_denom * I_3
    let (dual_rows, scale_denom) = dual_scaled(&rect);
    assert!(scale_denom.is_positive());
    assert_eq!(dual_rows.len(), 3);
    assert_eq!(dual_rows[0].len(), 5);
    let prod = mat_mul_bigint(&dual_rows, &transpose(&rect));
    for i in 0..3 {
        for j in 0..3 {
            let expected = if i == j { scale_denom.clone() } else { BigInt::zero() };
            assert_eq!(prod[i][j], expected);
        }
    }
}

#[test]
fn stress_2048bit_entries_no_nan_or_inf() {
    let mut rng = SplitMix64::new(0x2048_2048_1337_0001);

    // 1. 2048-bit skewed basis with moderate covolume (unimodular shear of small 4x4 diagonal)
    let big_shift: BigInt = (BigInt::one() << 2046) + rng.next_bigint_bits(2040);
    let diag = vec![
        vec![BigInt::from(17), BigInt::zero(), BigInt::zero(), BigInt::zero()],
        vec![BigInt::zero(), BigInt::from(29), BigInt::zero(), BigInt::zero()],
        vec![BigInt::zero(), BigInt::zero(), BigInt::from(43), BigInt::zero()],
        vec![BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::from(53)],
    ];
    let mut shear = vec![
        vec![BigInt::one(), big_shift.clone(), BigInt::zero(), BigInt::zero()],
        vec![BigInt::zero(), BigInt::one(), &big_shift >> 3, BigInt::zero()],
        vec![BigInt::zero(), BigInt::zero(), BigInt::one(), &big_shift >> 5],
        vec![BigInt::zero(), BigInt::zero(), BigInt::zero(), BigInt::one()],
    ];
    shear[3][0] = BigInt::from(0);
    let basis_2048 = mat_mul_bigint(&shear, &diag);
    assert!(basis_2048[0][1].bits() >= 2048);

    // LLL must reduce 2048-bit basis cleanly with exact unimodularity and Lovász
    let (b_red, u_red, hit) = lll_reduce_with_transform_budget(&basis_2048, 0.99, 200_000);
    assert!(!hit);
    assert_eq!(mat_mul_bigint(&u_red, &basis_2048), b_red);
    assert_eq!(det_bigint(&u_red).abs(), BigInt::one());
    assert!(verify_lovasz(&b_red, 0.99));

    // Covolume & GSO on reduced basis and unreduced 2048-bit basis: no NaN, covolume finite
    let cov = covolume(&basis_2048);
    assert!(cov.is_finite() && (cov - (17.0 * 29.0 * 43.0 * 53.0)).abs() < 1e-6);

    let (mu_raw, _bstar_raw, _nsq_raw) = gram_schmidt(&basis_2048);
    for row in &mu_raw {
        for &val in row {
            assert!(!val.is_nan(), "NaN in GSO mu on 2048-bit basis");
        }
    }
    let (mu_red, bstar_red, nsq_red) = gram_schmidt(&b_red);
    for row in &mu_red {
        for &val in row {
            assert!(val.is_finite(), "non-finite mu in reduced 2048-bit GSO");
        }
    }
    for row in &bstar_red {
        for &val in row {
            assert!(val.is_finite(), "non-finite b_star in reduced 2048-bit GSO");
        }
    }
    for &val in &nsq_red {
        assert!(val.is_finite() && val > 0.0, "invalid norm_sq in reduced GSO");
    }

    // 2. Large-determinant basis where det_sq > f64::MAX (~2^1600) while covolume (~2^800) fits in f64
    let p400: BigInt = (BigInt::one() << 399) + BigInt::from(12345);
    let q400: BigInt = (BigInt::one() << 399) + BigInt::from(67891);
    let large_det_basis = vec![
        vec![p400.clone(), BigInt::zero()],
        vec![BigInt::zero(), q400.clone()],
    ];
    assert!(det_sq(&large_det_basis).bits() > 1590);
    let cov_large = covolume(&large_det_basis);
    assert!(
        cov_large.is_finite() && cov_large > 0.0,
        "covolume overflowed on 1600-bit det_sq: {cov_large}"
    );
    let l2c = log2_covolume(&large_det_basis);
    assert!((l2c - 798.0).abs() < 1.0, "log2_covolume = {l2c}");
}

#[test]
fn budget_exhaustion_returns_cleanly_without_panicking() {
    // 10D non-trivial lattice so max_nodes = 10 definitely truncates enumeration
    let mut rng = SplitMix64::new(0xbadc_0ffe_e001_0002);
    let n = 10;
    let mut basis = vec![vec![BigInt::zero(); n]; n];
    basis[0][0] = BigInt::from(10007);
    for i in 1..n {
        basis[i][0] = BigInt::from((rng.next_u64() % 10007) as i64);
        basis[i][i] = BigInt::one();
    }

    let (sv, sv_hit) = svp_enum(&basis, 10);
    assert!(sv.is_some());
    assert!(sv_hit, "svp_enum with max_nodes=10 on 10D lattice should hit budget");

    let target: Vec<BigInt> = (0..n)
        .map(|_| BigInt::from((rng.next_u64() % 500) as i64))
        .collect();
    let (cv, cv_hit) = cvp_enum(&basis, &target, 10);
    assert!(cv.is_some());
    assert!(cv_hit, "cvp_enum with max_nodes=10 on 10D lattice should hit budget");

    let (b_bkz, u_bkz, bkz_hit) = bkz_reduce_with_transform(&basis, 8, 2, 10);
    assert!(bkz_hit, "bkz_reduce_with_transform with max_nodes=10 should hit budget");
    assert_eq!(mat_mul_bigint(&u_bkz, &basis), b_bkz);
    assert_eq!(det_bigint(&u_bkz).abs(), BigInt::one());

    let (b_lll, u_lll, lll_hit) = lll_reduce_with_transform_budget(&basis, 0.99, 1);
    assert!(lll_hit, "lll with max_swaps=1 should hit budget");
    assert_eq!(mat_mul_bigint(&u_lll, &basis), b_lll);
    assert_eq!(det_bigint(&u_lll).abs(), BigInt::one());
}

#[test]
fn klein_gpv_discrete_gaussian_sampler_statistics() {
    let mut rng = SplitMix64::new(0xdead_beef_4242_1337);

    // 1D discrete Gaussian check: center = 7.3, sigma = 5.0
    let mut sum_1d = 0.0f64;
    let mut sum_sq_1d = 0.0f64;
    let n_1d = 2_000usize;
    for _ in 0..n_1d {
        let x = sample_discrete_gaussian_z(7.3, 5.0, &mut || rng.next_u64())
            .to_f64()
            .unwrap();
        sum_1d += x;
        sum_sq_1d += (x - 7.3) * (x - 7.3);
    }
    let mean_1d = sum_1d / (n_1d as f64);
    let var_1d = sum_sq_1d / (n_1d as f64);
    assert!((mean_1d - 7.3).abs() < 0.6, "1D mean = {mean_1d}");
    assert!((var_1d - 25.0).abs() < 4.0, "1D var = {var_1d}");

    // 3D lattice Klein / GPV sampler check: 2,000 deterministic samples
    let basis = vec![
        vec![BigInt::from(3), BigInt::from(1), BigInt::from(0)],
        vec![BigInt::from(0), BigInt::from(3), BigInt::from(1)],
        vec![BigInt::from(1), BigInt::from(0), BigInt::from(3)],
    ];
    let center = vec![BigInt::from(10), BigInt::from(-5), BigInt::from(7)];
    let sigma = 12.0f64;
    let num_samples = 2_000usize;

    let mut mean = [0.0f64; 3];
    let mut max_norm = 0.0f64;
    let mut next_u64 = || rng.next_u64();

    for _ in 0..num_samples {
        let sample = sample_discrete_gaussian_lattice(&basis, &center, sigma, &mut next_u64)
            .expect("sampler must succeed");
        assert!(
            contains(&basis, &sample),
            "sampled vector {sample:?} not in lattice!"
        );
        let mut d2 = 0.0f64;
        for l in 0..3 {
            let s_f = sample[l].to_f64().unwrap();
            let c_f = center[l].to_f64().unwrap();
            mean[l] += s_f;
            d2 += (s_f - c_f) * (s_f - c_f);
        }
        max_norm = max_norm.max(d2.sqrt());
    }

    for l in 0..3 {
        mean[l] /= num_samples as f64;
        let c_f = center[l].to_f64().unwrap();
        // Standard error = sigma / sqrt(2000) ≈ 0.27; allow 6 sigma SE (~1.6)
        assert!(
            (mean[l] - c_f).abs() < 1.6,
            "empirical mean[{l}] = {}, expected ≈ {c_f}",
            mean[l]
        );
    }
    // Tail bound: ||v - center|| <= 6 * sigma * sqrt(3) ≈ 124.7
    assert!(
        max_norm < 6.0 * sigma * (3.0f64).sqrt(),
        "max deviation norm {max_norm} exceeded tail bound"
    );

    // Determinism check
    let mut r1 = SplitMix64::new(999);
    let mut r2 = SplitMix64::new(999);
    let s1 = sample_discrete_gaussian_lattice(&basis, &center, sigma, &mut || r1.next_u64()).unwrap();
    let s2 = sample_discrete_gaussian_lattice(&basis, &center, sigma, &mut || r2.next_u64()).unwrap();
    assert_eq!(s1, s2);

    // Error handling checks
    assert!(sample_discrete_gaussian_lattice(&basis, &center, 0.0, &mut || 0).is_err());
    assert!(sample_discrete_gaussian_lattice(&basis, &center[..2], sigma, &mut || 0).is_err());
}

#[test]
fn constructions_all_six_verified() {
    // 1. q_ary_perp: includes non-invertible leading block and composite q = 12
    let q_comp = BigInt::from(12);
    let a_mat: Vec<Vec<BigInt>> = vec![
        vec![0, 2, 3, 5, 7],
        vec![0, 4, 6, 1, 9],
    ]
    .into_iter()
    .map(|r| r.into_iter().map(BigInt::from).collect())
    .collect();
    let perp = q_ary_perp(&a_mat, &q_comp).expect("q_ary_perp must succeed");
    assert_eq!(perp.len(), 5);
    assert_canonical_hnf(&perp);
    // Every basis vector v must satisfy A * v == 0 (mod q)
    for v in &perp {
        for a_row in &a_mat {
            let dot: BigInt = a_row.iter().zip(v).map(|(a, x)| a * x).sum();
            assert_eq!(
                dot.mod_floor(&q_comp),
                BigInt::zero(),
                "perp row {v:?} violated A*v = 0 mod 12"
            );
        }
    }
    // Verify a known kernel vector [1, 0, 0, 0, 0] is in Lambda_q^perp(A) (since col 0 of A is 0)
    assert!(contains(
        &perp,
        &[1, 0, 0, 0, 0].into_iter().map(BigInt::from).collect::<Vec<_>>()
    ));
    // Verify non-kernel vector [0, 1, 0, 0, 0] is NOT in Lambda_q^perp(A)
    assert!(!contains(
        &perp,
        &[0, 1, 0, 0, 0].into_iter().map(BigInt::from).collect::<Vec<_>>()
    ));

    // 2. q_ary_image: y = A * s (mod q) must lie in Lambda_q(A)
    let q_prime = BigInt::from(97);
    let a_img: Vec<Vec<BigInt>> = vec![
        vec![3, 14],
        vec![15, 92],
        vec![65, 35],
        vec![89, 79],
    ]
    .into_iter()
    .map(|r| r.into_iter().map(BigInt::from).collect())
    .collect();
    let img = q_ary_image(&a_img, &q_prime).expect("q_ary_image must succeed");
    assert_eq!(img.len(), 4);
    assert_canonical_hnf(&img);
    let s = vec![BigInt::from(17), BigInt::from(42)];
    let y: Vec<BigInt> = a_img
        .iter()
        .map(|row| {
            let dot: BigInt = row.iter().zip(&s).map(|(a, si)| a * si).sum();
            dot.mod_floor(&q_prime)
        })
        .collect();
    assert!(contains(&img, &y), "A*s mod q must be in Lambda_q(A)");
    // Shifting by q * e_2 stays in Lambda_q(A)
    let mut y_shift = y.clone();
    y_shift[2] += &q_prime;
    assert!(contains(&img, &y_shift));

    // 3. ntru_lattice: toy N=7, q=257 HPS98 cyclic convolution recovers short (f, g)
    let n_ntru = 7usize;
    let q_ntru = BigInt::from(257);
    let f = vec![1i64, -1, 1, 0, 1, -1, 0]; // f(1) = 1, invertible in Z_257[x]/(x^7 - 1)
    let g = vec![0i64, 1, 0, -1, 1, 0, 0];
    // Compute f^-1 mod q in Z_257[x]/(x^7 - 1) using cyclic matrix inversion via Bareiss?
    // Even simpler: compute f_inv via small polynomial check or pick f = 1 + x - x^2 (invertible mod 257).
    // Verify h = f^-1 * g (mod q) directly by solving cyclic linear system over F_257!
    let mod_inv_p = |a: i64, p: i64| -> i64 {
        let a_bi = BigInt::from(a.rem_euclid(p));
        let p_bi = BigInt::from(p);
        let eg = a_bi.extended_gcd(&p_bi);
        assert!(eg.gcd.is_one());
        eg.x.mod_floor(&p_bi).to_i64().unwrap()
    };
    let mut mat = vec![vec![0i64; n_ntru + 1]; n_ntru];
    for j in 0..n_ntru {
        for i in 0..n_ntru {
            // (f * h)_j = sum_k f_k * h_{(j - k) mod N} = g_j
            let k = (j + n_ntru - i) % n_ntru;
            mat[j][i] = f[k].rem_euclid(257);
        }
        mat[j][n_ntru] = g[j].rem_euclid(257);
    }
    // Gaussian elimination mod 257
    for col in 0..n_ntru {
        let piv = (col..n_ntru).find(|&r| mat[r][col] != 0).unwrap();
        mat.swap(col, piv);
        let inv = mod_inv_p(mat[col][col], 257);
        for c in col..=n_ntru {
            mat[col][c] = (mat[col][c] * inv).rem_euclid(257);
        }
        for r in 0..n_ntru {
            if r != col && mat[r][col] != 0 {
                let factor = mat[r][col];
                for c in col..=n_ntru {
                    mat[r][c] = (mat[r][c] - factor * mat[col][c]).rem_euclid(257);
                }
            }
        }
    }
    let h_ntru: Vec<BigInt> = (0..n_ntru).map(|i| BigInt::from(mat[i][n_ntru])).collect();
    let ntru_b = ntru_lattice(&h_ntru, &q_ntru).expect("ntru_lattice must succeed");
    assert_eq!(ntru_b.len(), 2 * n_ntru);
    let fg_vec: Vec<BigInt> = f
        .iter()
        .chain(g.iter())
        .map(|&x| BigInt::from(x))
        .collect();
    assert!(
        contains(&ntru_b, &fg_vec),
        "(f, g) must lie in the NTRU lattice"
    );
    let (ntru_red, _) = lll_reduce_with_transform(&ntru_b, 0.99);
    let target_nsq = vec_norm_sq(&fg_vec);
    // Check that LLL finds (f, g) or a cyclic rotation / negation of (f, g) of the same minimal norm
    let found_fg = ntru_red.iter().any(|row| {
        if vec_norm_sq(row) != target_nsq {
            return false;
        }
        let r_f = &row[0..n_ntru];
        let r_g = &row[n_ntru..2 * n_ntru];
        // Verify r_f * h == r_g (mod q) in Z[x]/(x^N - 1)
        (0..n_ntru).all(|j| {
            let conv: BigInt = (0..n_ntru)
                .map(|i| &r_f[i] * &h_ntru[(j + n_ntru - i) % n_ntru])
                .sum();
            (conv - &r_g[j]).mod_floor(&q_ntru).is_zero()
        })
    });
    assert!(found_fg, "LLL on toy NTRU lattice must recover short (f, g) rotation");

    // 4. knapsack_lattice: toy Merkle-Hellman superincreasing subset-sum
    let mut superinc = Vec::new();
    let mut running = BigInt::from(3);
    for i in 0..10 {
        superinc.push(running.clone());
        running = &running * 2 + BigInt::from(1 + i);
    }
    let m_mh = &running + BigInt::from(17);
    let w_mh = BigInt::from(10007); // gcd(10007, m_mh) check
    let w_mh = if w_mh.gcd(&m_mh).is_one() {
        w_mh
    } else {
        BigInt::from(10009)
    };
    let pub_weights: Vec<BigInt> = superinc
        .iter()
        .map(|a| (a * &w_mh).mod_floor(&m_mh))
        .collect();
    let secret_bits = [1u8, 0, 1, 1, 0, 1, 0, 0, 1, 0];
    let target_sum: BigInt = pub_weights
        .iter()
        .zip(&secret_bits)
        .filter(|&(_, &b)| b == 1)
        .map(|(w, _)| w)
        .sum();
    let knap_b = knapsack_lattice(&pub_weights, &target_sum).expect("knapsack_lattice must succeed");
    let (knap_red, _) = lll_reduce_with_transform(&knap_b, 0.99);
    let recovered_subset = knap_red.iter().any(|row| {
        if !row[10].is_zero() || !row[0..10].iter().all(|x| x.abs().is_one()) {
            return false;
        }
        for sign in [BigInt::one(), -BigInt::one()] {
            let bits: Vec<u8> = row[0..10]
                .iter()
                .map(|x| if x * &sign == BigInt::one() { 1 } else { 0 })
                .collect();
            let s: BigInt = pub_weights
                .iter()
                .zip(&bits)
                .filter(|&(_, &b)| b == 1)
                .map(|(w, _)| w)
                .sum();
            if s == target_sum && bits == secret_bits {
                return true;
            }
        }
        false
    });
    assert!(
        recovered_subset,
        "CJLOSS knapsack lattice LLL must recover toy Merkle-Hellman bits"
    );

    // 5. kannan_embedding: solves CVP via SVP/LLL
    let cvp_basis = vec![
        vec![BigInt::from(10), BigInt::from(3), BigInt::from(0)],
        vec![BigInt::from(0), BigInt::from(10), BigInt::from(2)],
        vec![BigInt::from(1), BigInt::from(0), BigInt::from(10)],
    ];
    let true_lat: Vec<BigInt> = (0..3)
        .map(|j| &cvp_basis[0][j] * 3 - &cvp_basis[1][j] * 2 + &cvp_basis[2][j] * 4)
        .collect();
    let err = vec![BigInt::from(1), BigInt::from(-1), BigInt::from(1)];
    let cvp_target: Vec<BigInt> = true_lat.iter().zip(&err).map(|(a, e)| a + e).collect();
    let weight = BigInt::from(2);
    let k_emb = kannan_embedding(&cvp_basis, &cvp_target, &weight).expect("kannan_embedding");
    let (k_red, _) = lll_reduce_with_transform(&k_emb, 0.99);
    let found_cvp = k_red.iter().any(|row| {
        if row[3].abs() != weight {
            return false;
        }
        let sign = if row[3] == weight {
            BigInt::one()
        } else {
            -BigInt::one()
        };
        let cand: Vec<BigInt> = (0..3)
            .map(|j| &cvp_target[j] - &row[j] * &sign)
            .collect();
        cand == true_lat
    });
    assert!(found_cvp, "Kannan embedding + LLL must recover closest lattice vector");

    // 6. hnp_lattice: synthetic 64-bit prime HNP with 8 leaked MSBs recovers secret
    let q_hnp = BigInt::from(18_446_744_073_709_551_557u64); // 64-bit prime
    let secret = BigInt::from(0x3141_5926_5358_9793u64);
    let leaked_bits = 8u32;
    let k_bits = (q_hnp.bits() as usize) - (leaked_bits as usize);
    let k_mask = (BigInt::one() << k_bits) - BigInt::one();

    let mut rng = SplitMix64::new(0x7777_8888_9999_aaaa);
    let mut samples = Vec::new();
    for _ in 0..16 {
        let t_i = BigInt::from(rng.next_u64()).mod_floor(&q_hnp);
        let k_i = (BigInt::from(rng.next_u64()) & &k_mask) | BigInt::one();
        // k_i = t_i * secret + u_i (mod q) => u_i = k_i - t_i * secret (mod q)
        let u_i = (&k_i - &t_i * &secret).mod_floor(&q_hnp);
        samples.push((t_i, u_i, leaked_bits));
    }
    let hnp_b = hnp_lattice(&q_hnp, &samples).expect("hnp_lattice must succeed");
    assert_eq!(hnp_b.len(), samples.len() + 2);
    let (hnp_red, _) = lll_reduce_with_transform(&hnp_b, 0.99);
    let target_emb = &q_hnp * 2;
    let recovered_secret = hnp_red.iter().any(|row| {
        let emb = &row[samples.len() + 1];
        if emb.abs() != target_emb {
            return false;
        }
        let sign = if *emb == target_emb {
            BigInt::one()
        } else {
            -BigInt::one()
        };
        let d_cand: BigInt = ((&row[samples.len()] * &sign) / BigInt::from(2)).mod_floor(&q_hnp);
        d_cand == secret || (&q_hnp - &d_cand) == secret
    });
    assert!(
        recovered_secret,
        "hnp_lattice + LLL must recover synthetic HNP secret"
    );
}

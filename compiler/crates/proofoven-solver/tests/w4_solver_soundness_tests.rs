use std::collections::BTreeMap;
use std::str::FromStr;

use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_solver::{
    Ac4Result, ArithConstraint, BvExpr, CnfFormula, FpPoly, GroebnerResult, LinExpr, LratProof,
    LratStep, LraResult, MilpModel, MilpSense, MilpStatus, QfFfResult, Rat, SatResult,
    SolverBudget, UfConstraint, UfTerm, UfliaResult, UniquenessResult, check_qfff_uniqueness,
    groebner_basis, is_prime_bigint, solve_ac4_linear_first, solve_lra, solve_milp,
    solve_milp_fallback, solve_qfff, solve_sat, solve_uflia, univariate_roots, verify_lrat,
};

#[cfg(feature = "bundled-cadical")]
use proofoven_solver::solve_cnf_cadical;
#[cfg(feature = "bundled-highs")]
use proofoven_solver::solve_milp_highs;

const BN254_PRIME: &str =
    "21888242871839275222246405745257275088548364400416034343698204186575808495617";
const BLS12_381_PRIME: &str =
    "52435875175126190479447740508185965837690552500527637822603658699938581184513";
const GOLDILOCKS_PRIME: &str = "18446744069414584321"; // 2^64 - 2^32 + 1
const MERSENNE_61: &str = "2305843009213693951"; // 2^61 - 1

fn bn254() -> BigInt {
    BigInt::from_str(BN254_PRIME).expect("valid BN254 prime")
}

fn bls12_381() -> BigInt {
    BigInt::from_str(BLS12_381_PRIME).expect("valid BLS12-381 prime")
}

fn assert_witness_pair_valid(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    private_vars: &[String],
    w1: &BTreeMap<String, BigInt>,
    w2: &BTreeMap<String, BigInt>,
) {
    let mut full1 = BTreeMap::new();
    let mut full2 = BTreeMap::new();
    for (k, v) in public_assign {
        full1.insert(k.clone(), v.clone());
        full2.insert(k.clone(), v.clone());
    }
    // Self-contained counterexamples may carry an alternative shared public assignment.
    for (k, v) in w1 {
        full1.insert(k.clone(), v.clone());
    }
    for (k, v) in w2 {
        full2.insert(k.clone(), v.clone());
    }
    for pv in public_assign.keys() {
        assert_eq!(
            full1.get(pv),
            full2.get(pv),
            "dual witnesses must share the same public assignment for `{pv}`"
        );
    }
    assert!(
        private_vars.iter().any(|v| full1.get(v) != full2.get(v)),
        "dual witnesses must differ on at least one private variable: w1={w1:?}, w2={w2:?}"
    );
    for (idx, p) in polys.iter().enumerate() {
        assert!(
            p.eval(&full1).is_zero(),
            "constraint {idx} failed on w1={full1:?}"
        );
        assert!(
            p.eval(&full2).is_zero(),
            "constraint {idx} failed on w2={full2:?}"
        );
    }
}

// ============================================================================
// 1. Deterministic Primality & Composite-Modulus Panic Immunity (DEEP-SLV-07)
// ============================================================================

#[test]
fn primality_check_rejects_composites_and_accepts_crypto_primes() {
    let composites: Vec<BigInt> = vec![
        BigInt::from(-7),
        BigInt::from(0),
        BigInt::from(1),
        BigInt::from(4),
        BigInt::from(9),
        BigInt::from(15),
        BigInt::from(25),
        BigInt::from(341),
        BigInt::from(561),  // Carmichael
        BigInt::from(1105), // Carmichael
        BigInt::from(1729), // Carmichael
        BigInt::from(2465), // Carmichael
        BigInt::from(2821), // Carmichael
        BigInt::from(6601), // Carmichael
        BigInt::from(u64::MAX), // 2^64 - 1
    ];
    for c in &composites {
        assert!(
            !is_prime_bigint(c),
            "composite/non-prime {c} must be rejected"
        );
    }

    let primes: Vec<BigInt> = vec![
        BigInt::from(2),
        BigInt::from(3),
        BigInt::from(5),
        BigInt::from(7),
        BigInt::from(17),
        BigInt::from(65537),
        BigInt::from_str(MERSENNE_61).unwrap(),
        BigInt::from_str(GOLDILOCKS_PRIME).unwrap(),
        bn254(),
        bls12_381(),
    ];
    for p in &primes {
        assert!(is_prime_bigint(p), "prime {p} must be accepted");
    }
}

#[test]
fn composite_modulus_never_panics_in_qfff_or_ac4() {
    // Mirrors w4_05: prime = 15, 3*w*w == z, 3*w*z == x (formerly panicked in s_polynomial).
    for modulus in [0i64, 1, 4, 9, 15, 25, 561, 1729] {
        let m = BigInt::from(modulus);
        let w = FpPoly::var("w", m.clone());
        let z = FpPoly::var("z", m.clone());
        let x = FpPoly::var("x", m.clone());
        let three = FpPoly::from_i64(3, m.clone());
        let polys = vec![
            three.mul(&w).mul(&w).sub(&z),
            three.mul(&w).mul(&z).sub(&x),
        ];

        assert_eq!(
            groebner_basis(&polys, &m, SolverBudget::default()),
            GroebnerResult::BudgetExceeded
        );
        assert_eq!(
            solve_qfff(&polys, &m, SolverBudget::default()),
            QfFfResult::Unknown
        );
        assert_eq!(
            univariate_roots(&[BigInt::from(1), BigInt::from(0), BigInt::from(1)], &m, 100),
            None
        );

        let mut pub_in = BTreeMap::new();
        pub_in.insert("x".to_string(), BigInt::from(3));
        assert_eq!(
            check_qfff_uniqueness(
                &polys,
                &pub_in,
                &["w".to_string(), "z".to_string()],
                &m,
                SolverBudget::default(),
            ),
            UniquenessResult::Unknown
        );
        assert!(matches!(
            solve_ac4_linear_first(
                &polys,
                &pub_in,
                &["w".to_string(), "z".to_string()],
                &m,
                SolverBudget::default(),
            ),
            Ac4Result::Unknown { .. }
        ));
    }
}

#[test]
fn univariate_roots_zero_and_constant_polynomials_guarded() {
    let p = BigInt::from(17);
    assert_eq!(univariate_roots(&[], &p, 100), None);
    assert_eq!(univariate_roots(&[BigInt::from(0), BigInt::from(17)], &p, 100), None);
    assert_eq!(univariate_roots(&[BigInt::from(5)], &p, 100), Some(vec![]));
    assert_eq!(
        univariate_roots(&[BigInt::from(14), BigInt::from(1)], &p, 100),
        Some(vec![BigInt::from(3)])
    );
}

// ============================================================================
// 2. AC4 Universal Uniqueness & Joint-UNSAT (DEEP-SLV-02/03/08)
// ============================================================================

#[test]
fn ac4_qnr_and_non_cube_at_pub3_are_underconstrained_not_unsat() {
    // x^2 - pub == 0 over F_65537: 3 is a QNR mod 65537, yet system is SAT and has 2 roots.
    let p = BigInt::from(65537);
    let x = FpPoly::var("x", p.clone());
    let pub_v = FpPoly::var("pub_v", p.clone());
    let polys = vec![x.pow(2).sub(&pub_v)];
    let mut pub_assign = BTreeMap::new();
    pub_assign.insert("pub_v".to_string(), BigInt::from(3));
    let priv_vars = vec!["x".to_string()];

    match solve_ac4_linear_first(&polys, &pub_assign, &priv_vars, &p, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&polys, &pub_assign, &priv_vars, &witness_1, &witness_2);
        }
        other => panic!("expected UnderConstrained for x^2 == pub_v over F_65537, got {other:?}"),
    }

    // x^3 - pub == 0 over F_7 (7 == 1 mod 3): 3 is a non-cube mod 7, yet 1 has 3 cube roots!
    let p7 = BigInt::from(7);
    let x7 = FpPoly::var("x", p7.clone());
    let pub7 = FpPoly::var("pub_v", p7.clone());
    let polys7 = vec![x7.pow(3).sub(&pub7)];
    match solve_ac4_linear_first(&polys7, &pub_assign, &priv_vars, &p7, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&polys7, &pub_assign, &priv_vars, &witness_1, &witness_2);
        }
        other => panic!("expected UnderConstrained for x^3 == pub_v over F_7, got {other:?}"),
    }
}

#[test]
fn ac4_pub_bool_not_false_unsat_and_iszero_not_false_unique() {
    let p = BigInt::from(65537);

    // w4_04: PubBool: x*(x-1) == 0, y == x, called with pub x = 3 (outside domain {0,1}).
    let x = FpPoly::var("x", p.clone());
    let y = FpPoly::var("y", p.clone());
    let one = FpPoly::from_i64(1, p.clone());
    let pub_bool = vec![x.mul(&x.sub(&one)), y.sub(&x)];
    let mut pub_x3 = BTreeMap::new();
    pub_x3.insert("x".to_string(), BigInt::from(3));

    match solve_ac4_linear_first(
        &pub_bool,
        &pub_x3,
        &["y".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UniquelyDetermined { .. } => {}
        other => panic!("PubBool must NOT be OverConstrainedUnsat or UnderConstrained, got {other:?}"),
    }

    // w4_03: IsZeroGadget: out == 1 - x*inv, x*out == 0, called with pub x = 3.
    let out = FpPoly::var("out", p.clone());
    let inv = FpPoly::var("inv", p.clone());
    let is_zero = vec![
        out.sub(&one.sub(&x.mul(&inv))),
        x.mul(&out),
    ];
    let iszero_priv = vec!["out".to_string(), "inv".to_string()];
    match solve_ac4_linear_first(&is_zero, &pub_x3, &iszero_priv, &p, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&is_zero, &pub_x3, &iszero_priv, &witness_1, &witness_2);
            assert_eq!(witness_1["x"], BigInt::from(0));
            assert_eq!(witness_1["out"], BigInt::from(1));
        }
        other => panic!("IsZeroGadget MUST be UnderConstrained (at x=0), got {other:?}"),
    }
}

#[test]
fn ac4_catches_single_point_algebraic_traps_and_field_to_bits_p13() {
    let p = BigInt::from(65537);
    let x = FpPoly::var("x", p.clone());
    let w = FpPoly::var("w", p.clone());
    let mut pub_x3 = BTreeMap::new();
    pub_x3.insert("x".to_string(), BigInt::from(3));

    // Trap 1: (x^2 - 25) * w == 0 (unique w=0 at x=3, free w at x=±5).
    let quad_drop = vec![x.pow(2).sub(&FpPoly::from_i64(25, p.clone())).mul(&w)];
    match solve_ac4_linear_first(
        &quad_drop,
        &pub_x3,
        &["w".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&quad_drop, &pub_x3, &["w".to_string()], &witness_1, &witness_2);
        }
        other => panic!("expected UnderConstrained for QuadRankDrop, got {other:?}"),
    }

    // Trap 2: w^2 - (x - 3) == 0 (unique w=0 at x=3, two roots at x=4).
    let shifted_sq = vec![w.pow(2).sub(&x.sub(&FpPoly::from_i64(3, p.clone())))];
    match solve_ac4_linear_first(
        &shifted_sq,
        &pub_x3,
        &["w".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&shifted_sq, &pub_x3, &["w".to_string()], &witness_1, &witness_2);
        }
        other => panic!("expected UnderConstrained for w^2 - (x-3) == 0, got {other:?}"),
    }

    // Trap 3: (w - 1)*(w - x) == 0 at x = 1 (double root w=1 at x=1, 2 roots at x=2).
    let double_root = vec![w.sub(&FpPoly::from_i64(1, p.clone())).mul(&w.sub(&x))];
    let mut pub_x1 = BTreeMap::new();
    pub_x1.insert("x".to_string(), BigInt::from(1));
    match solve_ac4_linear_first(
        &double_root,
        &pub_x1,
        &["w".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&double_root, &pub_x1, &["w".to_string()], &witness_1, &witness_2);
        }
        other => panic!("expected UnderConstrained for (w-1)(w-x)==0, got {other:?}"),
    }

    // Trap 4: huge hidden root (x - 999999) * w == 0 over BN254 at x = 3.
    let pbn = bn254();
    let xb = FpPoly::var("x", pbn.clone());
    let wb = FpPoly::var("w", pbn.clone());
    let huge_trap = vec![xb.sub(&FpPoly::from_i64(999_999, pbn.clone())).mul(&wb)];
    match solve_ac4_linear_first(
        &huge_trap,
        &pub_x3,
        &["w".to_string()],
        &pbn,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&huge_trap, &pub_x3, &["w".to_string()], &witness_1, &witness_2);
            assert_eq!(witness_1["x"], BigInt::from(999_999));
        }
        other => panic!("expected UnderConstrained for huge hidden root trap, got {other:?}"),
    }

    // Trap 5: FieldToBits 4-bit decomposition over F_13 at x = 3 (unique at 3, aliases 0 & 13!).
    let make_bits = |prime: BigInt| {
        let one = FpPoly::from_i64(1, prime.clone());
        let b0 = FpPoly::var("b0", prime.clone());
        let b1 = FpPoly::var("b1", prime.clone());
        let b2 = FpPoly::var("b2", prime.clone());
        let b3 = FpPoly::var("b3", prime.clone());
        let xp = FpPoly::var("x", prime.clone());
        vec![
            b0.mul(&b0.sub(&one)),
            b1.mul(&b1.sub(&one)),
            b2.mul(&b2.sub(&one)),
            b3.mul(&b3.sub(&one)),
            b0.add(&b1.scale(&BigInt::from(2)))
                .add(&b2.scale(&BigInt::from(4)))
                .add(&b3.scale(&BigInt::from(8)))
                .sub(&xp),
        ]
    };
    let bit_priv: Vec<String> = ["b0", "b1", "b2", "b3"].iter().map(|s| (*s).to_string()).collect();

    let bits_13 = make_bits(BigInt::from(13));
    match solve_ac4_linear_first(
        &bits_13,
        &pub_x3,
        &bit_priv,
        &BigInt::from(13),
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&bits_13, &pub_x3, &bit_priv, &witness_1, &witness_2);
        }
        other => panic!("FieldToBits mod 13 MUST be UnderConstrained, got {other:?}"),
    }

    // Positive control: FieldToBits 4-bit decomposition over F_17 is injective (0..15 < 17)!
    let bits_17 = make_bits(BigInt::from(17));
    match solve_ac4_linear_first(
        &bits_17,
        &pub_x3,
        &bit_priv,
        &BigInt::from(17),
        SolverBudget::default(),
    ) {
        Ac4Result::UniquelyDetermined { solved_vars, .. } => {
            assert_eq!(solved_vars["b0"], BigInt::from(1));
            assert_eq!(solved_vars["b1"], BigInt::from(1));
            assert_eq!(solved_vars["b2"], BigInt::from(0));
            assert_eq!(solved_vars["b3"], BigInt::from(0));
        }
        other => panic!("FieldToBits mod 17 MUST be UniquelyDetermined, got {other:?}"),
    }
}

#[test]
fn ac4_linear_unique_free_and_joint_unsat_cases() {
    let p = BigInt::from(65537);
    let x = FpPoly::var("x", p.clone());
    let y = FpPoly::var("y", p.clone());
    let pub_a = FpPoly::var("pub_a", p.clone());
    let mut pa = BTreeMap::new();
    pa.insert("pub_a".to_string(), BigInt::from(10));

    // x*(x - 1) == 0 (free witness) -> UnderConstrained
    let bool_only = vec![x.mul(&x.sub(&FpPoly::from_i64(1, p.clone())))];
    assert!(matches!(
        solve_ac4_linear_first(&bool_only, &BTreeMap::new(), &["x".into()], &p, SolverBudget::default()),
        Ac4Result::UnderConstrained { .. }
    ));

    // y == x + pub_a with x free -> UnderConstrained
    let free_shift = vec![y.sub(&x.add(&pub_a))];
    assert!(matches!(
        solve_ac4_linear_first(&free_shift, &pa, &["x".into(), "y".into()], &p, SolverBudget::default()),
        Ac4Result::UnderConstrained { .. }
    ));

    // x == pub_a -> UniquelyDetermined
    assert!(matches!(
        solve_ac4_linear_first(&[x.sub(&pub_a)], &pa, &["x".into()], &p, SolverBudget::default()),
        Ac4Result::UniquelyDetermined { .. }
    ));

    // Joint-UNSAT: 1 == 0 even with non-empty public_assign
    assert!(matches!(
        solve_ac4_linear_first(
            &[FpPoly::from_i64(1, p.clone())],
            &pa,
            &["x".into()],
            &p,
            SolverBudget::default(),
        ),
        Ac4Result::OverConstrainedUnsat { .. }
    ));

    // Joint-UNSAT: x == 0 && x == 1
    assert!(matches!(
        solve_ac4_linear_first(
            &[x.clone(), x.sub(&FpPoly::from_i64(1, p.clone()))],
            &pa,
            &["x".into()],
            &p,
            SolverBudget::default(),
        ),
        Ac4Result::OverConstrainedUnsat { .. }
    ));
}

#[test]
fn ac4_gf2_and_254_255_bit_primes_and_mod_p_non_u16_trap() {
    // GF(2): prime = 2
    let p2 = BigInt::from(2);
    let w2 = FpPoly::var("w", p2.clone());
    let pub2 = FpPoly::var("pub_x", p2.clone());
    let mut pa2 = BTreeMap::new();
    pa2.insert("pub_x".to_string(), BigInt::from(1));

    // Over GF(2), w^2 == pub_x is a bijection (Frobenius: 0^2=0, 1^2=1).
    match solve_ac4_linear_first(&[w2.pow(2).sub(&pub2)], &pa2, &["w".into()], &p2, SolverBudget::default()) {
        Ac4Result::UniquelyDetermined { solved_vars, .. } => {
            assert_eq!(solved_vars["w"], BigInt::from(1));
        }
        other => panic!("w^2 == pub_x over GF(2) must be UniquelyDetermined, got {other:?}"),
    }
    // Over GF(2), w*(w-1) == 0 is identically 0 -> UnderConstrained ({0, 1}).
    assert!(matches!(
        solve_ac4_linear_first(
            &[w2.mul(&w2.sub(&FpPoly::from_i64(1, p2.clone())))],
            &BTreeMap::new(),
            &["w".into()],
            &p2,
            SolverBudget::default(),
        ),
        Ac4Result::UnderConstrained { .. }
    ));
    // Over GF(2), w == 0 && w == 1 -> OverConstrainedUnsat.
    assert!(matches!(
        solve_ac4_linear_first(
            &[w2.clone(), w2.sub(&FpPoly::from_i64(1, p2.clone()))],
            &BTreeMap::new(),
            &["w".into()],
            &p2,
            SolverBudget::default(),
        ),
        Ac4Result::OverConstrainedUnsat { .. }
    ));

    // BN254: 65537 * w == pub_x (unique!) and w^5 == pub_x (Poseidon bijection!)
    let pbn = bn254();
    let wbn = FpPoly::var("w", pbn.clone());
    let pub_bn = FpPoly::var("pub_x", pbn.clone());
    let mut pa3 = BTreeMap::new();
    pa3.insert("pub_x".to_string(), BigInt::from(3));
    assert!(matches!(
        solve_ac4_linear_first(
            &[wbn.scale(&BigInt::from(65537)).sub(&pub_bn)],
            &pa3,
            &["w".into()],
            &pbn,
            SolverBudget::default(),
        ),
        Ac4Result::UniquelyDetermined { .. }
    ));
    assert!(matches!(
        solve_ac4_linear_first(
            &[wbn.pow(5).sub(&pub_bn)],
            &pa3,
            &["w".into()],
            &pbn,
            SolverBudget::default(),
        ),
        Ac4Result::UniquelyDetermined { .. }
    ));

    // BLS12-381: w^2 == pub_x is under-constrained even if pub_x is huge or QNR.
    let pbls = bls12_381();
    let wbls = FpPoly::var("w", pbls.clone());
    let pub_bls = FpPoly::var("pub_x", pbls.clone());
    let sq_bls = vec![wbls.pow(2).sub(&pub_bls)];
    match solve_ac4_linear_first(&sq_bls, &pa3, &["w".into()], &pbls, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&sq_bls, &pa3, &["w".into()], &witness_1, &witness_2);
        }
        other => panic!("expected UnderConstrained over BLS12-381, got {other:?}"),
    }

    // DEEP-SLV-04 arithmetic trap mod 65537 (collides mod 2^16, wraps to 0 mod 65537!):
    // b0*(b0 - 1) == 0, 65537 * b0^2 + 3 == out  <==>  3 == out over F_65537.
    let p65537 = BigInt::from(65537);
    let b0 = FpPoly::var("b0", p65537.clone());
    let out = FpPoly::var("out", p65537.clone());
    let wrap_trap = vec![
        b0.mul(&b0.sub(&FpPoly::from_i64(1, p65537.clone()))),
        b0.pow(2)
            .scale(&BigInt::from(65537))
            .add(&FpPoly::from_i64(3, p65537.clone()))
            .sub(&out),
    ];
    let mut pa_out = BTreeMap::new();
    pa_out.insert("out".to_string(), BigInt::from(3));
    match solve_ac4_linear_first(&wrap_trap, &pa_out, &["b0".into()], &p65537, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&wrap_trap, &pa_out, &["b0".into()], &witness_1, &witness_2);
        }
        other => panic!("mod-65537 wrap trap must be UnderConstrained, got {other:?}"),
    }
}

// ============================================================================
// 3. QF_UFLIA Nelson-Oppen Splitting & Arrangement Disequalities (DEEP-SLV-06, R2-SLV-06, R2-SLV-09)
// ============================================================================

#[test]
fn uflia_deep_slv_06_multi_equality_conflict_split_is_sat() {
    // a2 == 1, b2 == 1, a1 >= 0, b1 >= 0, f(a1, a2) != f(b1, b2) => SAT (a1=0, b1=1)
    let arith = vec![
        ArithConstraint::eq(LinExpr::var("a2"), LinExpr::from_int(1)),
        ArithConstraint::eq(LinExpr::var("b2"), LinExpr::from_int(1)),
        ArithConstraint::ge(LinExpr::var("a1"), LinExpr::from_int(0)),
        ArithConstraint::ge(LinExpr::var("b1"), LinExpr::from_int(0)),
    ];
    let uf = vec![UfConstraint::Ne(
        UfTerm::app("f", vec![UfTerm::var("a1"), UfTerm::var("a2")]),
        UfTerm::app("f", vec![UfTerm::var("b1"), UfTerm::var("b2")]),
    )];
    let int_vars: Vec<String> = ["a1", "b1", "a2", "b2"].iter().map(|s| (*s).to_string()).collect();
    match solve_uflia(&arith, &uf, &int_vars, SolverBudget::default()) {
        UfliaResult::Sat(model) => assert!(model.verify(&arith, &uf, &int_vars)),
        other => panic!("expected SAT on multi-equality conflict split, got {other:?}"),
    }

    // 3-variable split: a2 == 1, b2 == 1, a3 == 2, b3 == 2, a1,b1 >= 0, f(a1,a2,a3) != f(b1,b2,b3)
    let arith3 = vec![
        ArithConstraint::eq(LinExpr::var("a2"), LinExpr::from_int(1)),
        ArithConstraint::eq(LinExpr::var("b2"), LinExpr::from_int(1)),
        ArithConstraint::eq(LinExpr::var("a3"), LinExpr::from_int(2)),
        ArithConstraint::eq(LinExpr::var("b3"), LinExpr::from_int(2)),
        ArithConstraint::ge(LinExpr::var("a1"), LinExpr::from_int(0)),
        ArithConstraint::ge(LinExpr::var("b1"), LinExpr::from_int(0)),
    ];
    let uf3 = vec![UfConstraint::Ne(
        UfTerm::app("f", vec![UfTerm::var("a1"), UfTerm::var("a2"), UfTerm::var("a3")]),
        UfTerm::app("f", vec![UfTerm::var("b1"), UfTerm::var("b2"), UfTerm::var("b3")]),
    )];
    let int_vars3: Vec<String> = ["a1", "b1", "a2", "b2", "a3", "b3"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    match solve_uflia(&arith3, &uf3, &int_vars3, SolverBudget::default()) {
        UfliaResult::Sat(model) => assert!(model.verify(&arith3, &uf3, &int_vars3)),
        other => panic!("expected SAT on 3-var conflict split, got {other:?}"),
    }
}

#[test]
fn uflia_r2_slv_06_arrangement_disequalities_sat_and_unsat() {
    let uf = vec![
        UfConstraint::Eq(UfTerm::app("f", vec![UfTerm::var("x")]), UfTerm::var("y")),
        UfConstraint::Eq(UfTerm::app("f", vec![UfTerm::var("w")]), UfTerm::var("z")),
    ];
    let int_vars: Vec<String> = ["w", "x", "y", "z"].iter().map(|s| (*s).to_string()).collect();

    // SAT: y == 1, z == 2, 0 <= x <= 1, w == 0 => forces x = 1.
    let arith_sat = vec![
        ArithConstraint::eq(LinExpr::var("y"), LinExpr::from_int(1)),
        ArithConstraint::eq(LinExpr::var("z"), LinExpr::from_int(2)),
        ArithConstraint::ge(LinExpr::var("x"), LinExpr::from_int(0)),
        ArithConstraint::le(LinExpr::var("x"), LinExpr::from_int(1)),
        ArithConstraint::eq(LinExpr::var("w"), LinExpr::from_int(0)),
    ];
    match solve_uflia(&arith_sat, &uf, &int_vars, SolverBudget::default()) {
        UfliaResult::Sat(model) => {
            assert!(model.verify(&arith_sat, &uf, &int_vars));
            assert_eq!(model.arith["x"], Rat::from_int(1));
        }
        other => panic!("expected SAT with arrangement disequalities, got {other:?}"),
    }

    // UNSAT: y == 1, z == 2, x == 0, w == 0.
    let arith_unsat = vec![
        ArithConstraint::eq(LinExpr::var("y"), LinExpr::from_int(1)),
        ArithConstraint::eq(LinExpr::var("z"), LinExpr::from_int(2)),
        ArithConstraint::eq(LinExpr::var("x"), LinExpr::from_int(0)),
        ArithConstraint::eq(LinExpr::var("w"), LinExpr::from_int(0)),
    ];
    assert!(matches!(
        solve_uflia(&arith_unsat, &uf, &int_vars, SolverBudget::default()),
        UfliaResult::Unsat(_)
    ));

    // Soundness of arrangement disequality branching:
    // a == 0, b == 0, 1 <= x <= 2, 1 <= y <= 2, f(a) == x, f(b) == y => SAT (x == y).
    let arith_eq_split = vec![
        ArithConstraint::eq(LinExpr::var("a"), LinExpr::from_int(0)),
        ArithConstraint::eq(LinExpr::var("b"), LinExpr::from_int(0)),
        ArithConstraint::ge(LinExpr::var("x"), LinExpr::from_int(1)),
        ArithConstraint::le(LinExpr::var("x"), LinExpr::from_int(2)),
        ArithConstraint::ge(LinExpr::var("y"), LinExpr::from_int(1)),
        ArithConstraint::le(LinExpr::var("y"), LinExpr::from_int(2)),
    ];
    let uf_eq_split = vec![
        UfConstraint::Eq(UfTerm::app("f", vec![UfTerm::var("a")]), UfTerm::var("x")),
        UfConstraint::Eq(UfTerm::app("f", vec![UfTerm::var("b")]), UfTerm::var("y")),
    ];
    let ivs: Vec<String> = ["a", "b", "x", "y"].iter().map(|s| (*s).to_string()).collect();
    match solve_uflia(&arith_eq_split, &uf_eq_split, &ivs, SolverBudget::default()) {
        UfliaResult::Sat(model) => {
            assert!(model.verify(&arith_eq_split, &uf_eq_split, &ivs));
            assert_eq!(model.arith["x"], model.arith["y"]);
        }
        other => panic!("expected SAT on arrangement ne-literal split, got {other:?}"),
    }
}

#[test]
fn lra_zero_coefficient_linexpr_normalized_without_panic() {
    let mut zcoeffs = BTreeMap::new();
    zcoeffs.insert("x".to_string(), Rat::zero());
    let zero_x = LinExpr {
        coeffs: zcoeffs,
        constant: Rat::zero(),
    };
    assert!(matches!(
        solve_lra(
            &[ArithConstraint::eq(zero_x.clone(), LinExpr::from_int(0))],
            SolverBudget::default(),
        ),
        LraResult::Sat(_)
    ));
    assert!(matches!(
        solve_lra(
            &[ArithConstraint::eq(zero_x, LinExpr::from_int(1))],
            SolverBudget::default(),
        ),
        LraResult::Unsat(_)
    ));

    let x = LinExpr::var("x");
    assert!(matches!(
        solve_lra(
            &[ArithConstraint::lt(x.sub(&x), LinExpr::from_int(1))],
            SolverBudget::default(),
        ),
        LraResult::Sat(_)
    ));
    assert!(matches!(
        solve_lra(
            &[ArithConstraint::ge(x.sub(&x), LinExpr::from_int(1))],
            SolverBudget::default(),
        ),
        LraResult::Unsat(_)
    ));
}

// ============================================================================
// 4. MILP (HiGHS + Fallback) & CaDiCaL LRAT Soundness (DEEP-SLV-14, R2-SLV-02/09)
// ============================================================================

#[test]
fn milp_fallback_continuous_lp_tiny_span_large_finite_and_unbounded() {
    // R2-SLV-02: min (x + y) s.t. x + y == 1, 0 <= x, y <= 1 => Optimal 1.0 (NOT Infeasible).
    let mut lp = MilpModel::new(MilpSense::Minimize);
    let x = lp.add_continuous_var("x", 0.0, 1.0, 1.0);
    let y = lp.add_continuous_var("y", 0.0, 1.0, 1.0);
    lp.add_eq(vec![(x, 1.0), (y, 1.0)], 1.0);
    let sol = solve_milp_fallback(&lp).expect("LP solve ok");
    assert_eq!(sol.status, MilpStatus::Optimal);
    assert!((sol.objective_value - 1.0).abs() < 1e-6);

    // Tiny span continuous case (span = 1e-6).
    let mut tiny = MilpModel::new(MilpSense::Minimize);
    let tx = tiny.add_continuous_var("tx", 0.5, 0.5 + 1e-6, 1.0);
    tiny.add_eq(vec![(tx, 1.0)], 0.5 + 5e-7);
    let tsol = solve_milp_fallback(&tiny).expect("tiny LP ok");
    assert_eq!(tsol.status, MilpStatus::Optimal);
    assert!((tsol.value(tx) - (0.5 + 5e-7)).abs() < 1e-8);

    // Large finite variable: x = 5e6 must NOT be silently clamped to 1e6.
    let mut big = MilpModel::new(MilpSense::Minimize);
    let bx = big.add_integer_var("bx", 0.0, 1e7, 1.0);
    big.add_ge(vec![(bx, 1.0)], 5e6);
    let bsol = solve_milp_fallback(&big).expect("big finite MILP ok");
    assert_eq!(bsol.status, MilpStatus::Optimal);
    assert!((bsol.value(bx) - 5e6).abs() < 1e-3);

    // Unbounded variable: MUST fail closed to Unknown (never clamp to [-1e6, 1e6]).
    let mut unb = MilpModel::new(MilpSense::Maximize);
    let ux = unb.add_continuous_var("ux", f64::NEG_INFINITY, f64::INFINITY, 1.0);
    unb.add_ge(vec![(ux, 1.0)], 0.0);
    let usol = solve_milp_fallback(&unb).expect("unbounded fallback returns Unknown");
    assert_eq!(usol.status, MilpStatus::Unknown);

    // Mixed integer + continuous feasible.
    let mut mix = MilpModel::new(MilpSense::Minimize);
    let mb = mix.add_binary_var("b", 0.0);
    let mx = mix.add_continuous_var("mx", 0.0, 1.0, 1.0);
    let my = mix.add_continuous_var("my", 0.0, 1.0, 1.0);
    mix.add_eq(vec![(mx, 1.0), (my, 1.0), (mb, -1.0)], 0.0);
    mix.add_ge(vec![(mb, 1.0)], 1.0);
    let msol = solve_milp_fallback(&mix).expect("mixed MILP ok");
    assert_eq!(msol.status, MilpStatus::Optimal);
    assert!((msol.objective_value - 1.0).abs() < 1e-6);

    // Infeasible bounded LP.
    let mut inf = MilpModel::new(MilpSense::Minimize);
    let ix = inf.add_continuous_var("ix", 0.0, 1.0, 1.0);
    let iy = inf.add_continuous_var("iy", 0.0, 1.0, 1.0);
    inf.add_eq(vec![(ix, 1.0), (iy, 1.0)], 3.0);
    assert_eq!(
        solve_milp_fallback(&inf).unwrap().status,
        MilpStatus::Infeasible
    );
}

#[cfg(feature = "bundled-highs")]
#[test]
fn milp_highs_distinguishes_infeasible_vs_unbounded_and_verifies() {
    // Truly unbounded: max x s.t. x >= 0.
    let mut unb = MilpModel::new(MilpSense::Maximize);
    let ux = unb.add_continuous_var("ux", 0.0, f64::INFINITY, 1.0);
    unb.add_ge(vec![(ux, 1.0)], 0.0);
    assert_eq!(
        solve_milp_highs(&unb).unwrap().status,
        MilpStatus::Unbounded
    );

    // Infeasible with unbounded var: max x s.t. x >= 0, x <= -1.
    let mut inf = MilpModel::new(MilpSense::Maximize);
    let ix = inf.add_continuous_var("ix", f64::NEG_INFINITY, f64::INFINITY, 1.0);
    inf.add_ge(vec![(ix, 1.0)], 0.0);
    inf.add_le(vec![(ix, 1.0)], -1.0);
    assert_eq!(
        solve_milp_highs(&inf).unwrap().status,
        MilpStatus::Infeasible
    );

    // NaN bound rejected cleanly.
    let mut nan_m = MilpModel::new(MilpSense::Minimize);
    nan_m.add_continuous_var("nx", f64::NAN, 1.0, 1.0);
    assert!(solve_milp_highs(&nan_m).is_err());
}

#[cfg(feature = "bundled-cadical")]
#[test]
fn cadical_lrat_handles_tautologies_duplicates_and_invalid_lits() {
    let formula = CnfFormula {
        num_vars: 4,
        clauses: vec![
            vec![1, -1],       // leading tautology
            vec![2, 2, -2, 3], // tautology with duplicate
            vec![1, 1],        // duplicate unit
            vec![-1, 4],
            vec![4, 4, -1],    // duplicate binary
            vec![-4, -4],      // duplicate unit
        ],
    };
    match solve_cnf_cadical(formula.num_vars as u32, &formula.clauses) {
        SatResult::Unsat(proof) => {
            verify_lrat(&formula, &proof).expect("CaDiCaL LRAT proof must verify cleanly");
        }
        other => panic!("expected Unsat with verified LRAT proof, got {other:?}"),
    }

    assert_eq!(solve_cnf_cadical(1, &[vec![0]]), SatResult::Unknown);
    assert_eq!(solve_cnf_cadical(1, &[vec![i32::MIN]]), SatResult::Unknown);
}

// ============================================================================
// 5. SAT, LRAT, and QF_BV Boundary Soundness (DEEP-SLV-15, R2-SLV-09)
// ============================================================================

#[test]
fn sat_and_lrat_reject_invalid_literals_and_forged_proofs() {
    // SAT rejects lit == 0 and i32::MIN without panic.
    for bad in [vec![vec![0]], vec![vec![i32::MIN]], vec![vec![1, i32::MIN]]] {
        let f = CnfFormula {
            num_vars: 1,
            clauses: bad,
        };
        assert_eq!(solve_sat(&f), SatResult::Unknown);
    }

    // Genuine UNSAT CNF with duplicate literals and tautology verifies cleanly.
    let dup_f = CnfFormula {
        num_vars: 2,
        clauses: vec![vec![1, -1], vec![1, 1], vec![-1, -1]],
    };
    let SatResult::Unsat(valid_proof) = solve_sat(&dup_f) else {
        panic!("expected Unsat on duplicate-literal CNF");
    };
    verify_lrat(&dup_f, &valid_proof).expect("genuine proof must pass verify_lrat");

    // Forged / malformed LRAT proofs rejected.
    let base_f = CnfFormula {
        num_vars: 2,
        clauses: vec![vec![1], vec![-1]],
    };
    assert!(verify_lrat(&base_f, &LratProof::default()).is_err());
    assert!(
        verify_lrat(
            &CnfFormula { num_vars: 1, clauses: vec![] },
            &LratProof {
                steps: vec![LratStep { id: 1, clause: vec![], hints: vec![] }],
            },
        )
        .is_err()
    );
    assert!(
        verify_lrat(
            &CnfFormula { num_vars: 1, clauses: vec![vec![i32::MIN]] },
            &LratProof {
                steps: vec![LratStep { id: 2, clause: vec![], hints: vec![1] }],
            },
        )
        .is_err()
    );
    assert!(
        verify_lrat(
            &base_f,
            &LratProof {
                steps: vec![LratStep { id: 3, clause: vec![i32::MIN], hints: vec![1] }],
            },
        )
        .is_err()
    );
    assert!(
        verify_lrat(
            &base_f,
            &LratProof {
                steps: vec![
                    LratStep { id: 3, clause: vec![2, -2], hints: vec![] },
                ],
            },
        )
        .is_err()
    );
    assert!(
        verify_lrat(
            &base_f,
            &LratProof {
                steps: vec![
                    LratStep { id: 3, clause: vec![2, -2], hints: vec![] },
                    LratStep { id: 4, clause: vec![], hints: vec![3] },
                ],
            },
        )
        .is_err()
    );
    assert!(
        verify_lrat(
            &base_f,
            &LratProof {
                steps: vec![
                    LratStep { id: 2, clause: vec![], hints: vec![1, 2] },
                ],
            },
        )
        .is_err()
    );
    assert!(
        verify_lrat(
            &base_f,
            &LratProof {
                steps: vec![
                    LratStep { id: 3, clause: vec![], hints: vec![1, 2] },
                    LratStep { id: 3, clause: vec![], hints: vec![1, 2] },
                ],
            },
        )
        .is_err()
    );
}

#[test]
fn bv_expr_eval_guards_out_of_range_extract_and_shifts() {
    let env = BTreeMap::from([("x".to_string(), 0xdead_beef_cafe_babe_u64)]);
    let x = BvExpr::Var("x".to_string(), 64);

    assert_eq!(
        BvExpr::Extract {
            expr: Box::new(x.clone()),
            hi: 64,
            lo: 64,
        }
        .eval(&env),
        0
    );
    assert_eq!(
        BvExpr::Extract {
            expr: Box::new(x.clone()),
            hi: 70,
            lo: 65,
        }
        .eval(&env),
        0
    );
    let inv = BvExpr::Extract {
        expr: Box::new(x.clone()),
        hi: 5,
        lo: 10,
    };
    assert_eq!(inv.width(), 0);
    assert_eq!(inv.eval(&env), 0);

    let wide = BvExpr::Concat(Box::new(x.clone()), Box::new(x.clone()));
    assert_eq!(BvExpr::ShlConst(Box::new(wide.clone()), 64).eval(&env), 0);
    assert_eq!(BvExpr::ShrConst(Box::new(wide.clone()), 64).eval(&env), 0);
    assert_eq!(BvExpr::RotLConst(Box::new(wide.clone()), 3).eval(&env), 0);
    assert_eq!(BvExpr::RotRConst(Box::new(wide), 3).eval(&env), 0);
}

// ============================================================================
// 6. Wave W4 Red-Team Regressions (QF_FF determined-var eval, MILP cancellation, LRAT sparse IDs)
// ============================================================================

#[test]
fn qf_ff_finite_domain_check_tracks_determined_vars_without_silent_zero() {
    let p = BigInt::from(17u32);
    let one = FpPoly::constant(BigInt::from(1u32), p.clone());
    let p0 = FpPoly::var("p0", p.clone());
    let p1 = FpPoly::var("p1", p.clone());
    let d = FpPoly::var("d", p.clone());
    let b0 = FpPoly::var("b0", p.clone());
    let b1 = FpPoly::var("b1", p.clone());
    let two = FpPoly::constant(BigInt::from(2u32), p.clone());

    // Exact Bug #1 repro over F_17:
    //   d - p0^2 = 0, b0*(b0 - 1) = 0, b1*(b1 - 1) = 0, p0 - b0 - b1 = 0, b0*(d - 1) = 0
    // At p0 = 1 (d = 1), both (d=1, b0=0, b1=1) and (d=1, b0=1, b1=0) are valid.
    let repro_polys = vec![
        d.sub(&p0.mul(&p0)),
        b0.mul(&b0.sub(&one)),
        b1.mul(&b1.sub(&one)),
        p0.sub(&b0).sub(&b1),
        b0.mul(&d.sub(&one)),
    ];
    let priv_vars = vec!["d".to_string(), "b0".to_string(), "b1".to_string()];
    let pub0 = BTreeMap::from([("p0".to_string(), BigInt::zero())]);
    match solve_ac4_linear_first(&repro_polys, &pub0, &priv_vars, &p, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&repro_polys, &BTreeMap::new(), &priv_vars, &witness_1, &witness_2);
            assert_eq!(witness_1.get("p0"), Some(&BigInt::one()));
            assert_eq!(witness_2.get("p0"), Some(&BigInt::one()));
            assert_eq!(witness_1.get("d"), Some(&BigInt::one()));
            assert_eq!(witness_2.get("d"), Some(&BigInt::one()));
        }
        other => panic!("expected UnderConstrained on F_17 repro, got {other:?}"),
    }

    // Variant where `d` depends on a second public input `p1` absent from `rem_polys`.
    let pub2_polys = vec![
        d.sub(&p0).sub(&p1),
        b0.mul(&b0.sub(&one)),
        b1.mul(&b1.sub(&one)),
        p0.sub(&b0).sub(&b1),
        b0.mul(&d.sub(&one)),
    ];
    let pub01 = BTreeMap::from([
        ("p0".to_string(), BigInt::zero()),
        ("p1".to_string(), BigInt::zero()),
    ]);
    let res_pub2 =
        solve_ac4_linear_first(&pub2_polys, &pub01, &priv_vars, &p, SolverBudget::default());
    assert!(
        !matches!(res_pub2, Ac4Result::UniquelyDetermined { .. }),
        "must not certify UniquelyDetermined when d depends on unfixed public p1, got {res_pub2:?}"
    );
    if let Ac4Result::UnderConstrained {
        witness_1,
        witness_2,
        ..
    } = res_pub2
    {
        assert_witness_pair_valid(&pub2_polys, &BTreeMap::new(), &priv_vars, &witness_1, &witness_2);
    }

    // Variant where `d` is pinned by a bijective power `d^3 - p0 = 0` over F_17 (gcd(3, 16) = 1).
    let cube_polys = vec![
        d.mul(&d).mul(&d).sub(&p0),
        b0.mul(&b0.sub(&one)),
        b1.mul(&b1.sub(&one)),
        p0.sub(&b0).sub(&b1),
        b0.mul(&d.sub(&one)),
    ];
    match solve_ac4_linear_first(&cube_polys, &pub0, &priv_vars, &p, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            witness_1,
            witness_2,
            ..
        } => {
            assert_witness_pair_valid(&cube_polys, &BTreeMap::new(), &priv_vars, &witness_1, &witness_2);
            assert_eq!(witness_1.get("p0"), Some(&BigInt::one()));
            assert_eq!(witness_2.get("p0"), Some(&BigInt::one()));
        }
        other => panic!("expected UnderConstrained on bijective-power F_17 repro, got {other:?}"),
    }

    // Positive unique control 1:
    //   d - p0^2 = 0, b0*(b0-1)=0, b1*(b1-1)=0, p0 - b0 - b1 = 0, b0*(d-1) + (1-b0)*d = 0
    // Solutions: p0=0 -> (0,0,0), p0=1 -> (1,1,0), p0=2 -> unsat. Unique for every p0 in F_17.
    let unique_polys_1 = vec![
        d.sub(&p0.mul(&p0)),
        b0.mul(&b0.sub(&one)),
        b1.mul(&b1.sub(&one)),
        p0.sub(&b0).sub(&b1),
        b0.mul(&d.sub(&one)).add(&one.sub(&b0).mul(&d)),
    ];
    let pub1 = BTreeMap::from([("p0".to_string(), BigInt::one())]);
    for pub_pt in [&pub0, &pub1] {
        match solve_ac4_linear_first(&unique_polys_1, pub_pt, &priv_vars, &p, SolverBudget::default())
        {
            Ac4Result::UniquelyDetermined { solved_vars, .. } => {
                assert_eq!(solved_vars.get("d"), Some(&pub_pt["p0"]));
                assert_eq!(solved_vars.get("b0"), Some(&pub_pt["p0"]));
                assert_eq!(solved_vars.get("b1"), Some(&BigInt::zero()));
            }
            other => panic!("expected UniquelyDetermined on positive control 1, got {other:?}"),
        }
    }

    // Positive unique control 2:
    //   d - p0^2 = 0, b0*(b0-1)=0, b1*(b1-1)=0, p0 - b0 - 2*b1 = 0, b0*(d-1) = 0
    // Solutions: p0=0 -> (0,0,0), p0=1 -> (1,1,0), p0=2 -> (4,0,1), p0=3 -> unsat.
    let unique_polys_2 = vec![
        d.sub(&p0.mul(&p0)),
        b0.mul(&b0.sub(&one)),
        b1.mul(&b1.sub(&one)),
        p0.sub(&b0).sub(&two.mul(&b1)),
        b0.mul(&d.sub(&one)),
    ];
    match solve_ac4_linear_first(&unique_polys_2, &pub0, &priv_vars, &p, SolverBudget::default()) {
        Ac4Result::UniquelyDetermined { solved_vars, .. } => {
            assert_eq!(solved_vars.get("d"), Some(&BigInt::zero()));
            assert_eq!(solved_vars.get("b0"), Some(&BigInt::zero()));
            assert_eq!(solved_vars.get("b1"), Some(&BigInt::zero()));
        }
        other => panic!("expected UniquelyDetermined on positive control 2, got {other:?}"),
    }
}

#[test]
fn milp_exact_verifier_and_fbbt_resist_term_cancellation() {
    // Bug #2 repro: 1e16*y + 1.0*x - 1e16*z <= 0.5 with x = y = z = 1 (true LHS = 1.0 > 0.5).
    let mut inf_le = MilpModel::new(MilpSense::Minimize);
    let x = inf_le.add_integer_var("x", 1.0, 1.0, 1.0);
    let y = inf_le.add_integer_var("y", 1.0, 1.0, 0.0);
    let z = inf_le.add_integer_var("z", 1.0, 1.0, 0.0);
    inf_le.add_le(vec![(y, 1e16), (x, 1.0), (z, -1e16)], 0.5);

    let fb_le = solve_milp_fallback(&inf_le).expect("fallback le solve");
    assert_eq!(fb_le.status, MilpStatus::Infeasible);
    let best_le = solve_milp(&inf_le).expect("best le solve");
    assert_ne!(
        best_le.status,
        MilpStatus::Optimal,
        "must not accept strictly infeasible cancelling LE row as Optimal: {best_le:?}"
    );

    // Symmetric GE and EQ cancelling violations.
    let mut inf_ge = MilpModel::new(MilpSense::Minimize);
    let gx = inf_ge.add_binary_var("x", 1.0);
    let gy = inf_ge.add_binary_var("y", 0.0);
    let gz = inf_ge.add_binary_var("z", 0.0);
    inf_ge.add_ge(vec![(gx, 1.0)], 1.0);
    inf_ge.add_ge(vec![(gy, 1.0)], 1.0);
    inf_ge.add_ge(vec![(gz, 1.0)], 1.0);
    inf_ge.add_ge(vec![(gy, 1e16), (gx, 1.0), (gz, -1e16)], 1.5);
    assert_eq!(
        solve_milp_fallback(&inf_ge).unwrap().status,
        MilpStatus::Infeasible
    );
    assert_ne!(solve_milp(&inf_ge).unwrap().status, MilpStatus::Optimal);

    let mut inf_eq = MilpModel::new(MilpSense::Minimize);
    let ex = inf_eq.add_integer_var("x", 1.0, 1.0, 1.0);
    let ey = inf_eq.add_integer_var("y", 1.0, 1.0, 0.0);
    let ez = inf_eq.add_integer_var("z", 1.0, 1.0, 0.0);
    inf_eq.add_eq(vec![(ey, 1e16), (ex, 1.0), (ez, -1e16)], 0.0);
    assert_eq!(
        solve_milp_fallback(&inf_eq).unwrap().status,
        MilpStatus::Infeasible
    );
    assert_ne!(solve_milp(&inf_eq).unwrap().status, MilpStatus::Optimal);

    // Duplicate cancelling terms on the same variable: 1e16*x + 1.0*x - 1e16*x <= 0.5 with x = 1.
    let mut dup_inf = MilpModel::new(MilpSense::Minimize);
    let dx = dup_inf.add_integer_var("x", 1.0, 1.0, 1.0);
    dup_inf.add_le(vec![(dx, 1e16), (dx, 1.0), (dx, -1e16)], 0.5);
    assert_eq!(
        solve_milp_fallback(&dup_inf).unwrap().status,
        MilpStatus::Infeasible
    );
    assert_ne!(solve_milp(&dup_inf).unwrap().status, MilpStatus::Optimal);

    // Cancelling objective: min (1e16*y + 1.0*x - 1e16*z) with x = y = z = 1 => obj = 1.0 (not 0.0).
    let mut obj_m = MilpModel::new(MilpSense::Minimize);
    let ox = obj_m.add_integer_var("x", 1.0, 1.0, 1.0);
    let oy = obj_m.add_integer_var("y", 1.0, 1.0, 1e16);
    let oz = obj_m.add_integer_var("z", 1.0, 1.0, -1e16);
    let _ = (ox, oy, oz);
    let fb_obj = solve_milp_fallback(&obj_m).expect("fallback obj solve");
    assert_eq!(fb_obj.status, MilpStatus::Optimal);
    assert!((fb_obj.objective_value - 1.0).abs() < 1e-9);
    let best_obj = solve_milp(&obj_m).expect("best obj solve");
    if best_obj.status == MilpStatus::Optimal {
        assert!((best_obj.objective_value - 1.0).abs() < 1e-6);
    }

    // Cancelling row with continuous variable x in [0, 1]: max x s.t. 1e16*y + x - 1e16*z <= 0.5.
    let mut cont = MilpModel::new(MilpSense::Maximize);
    let cx = cont.add_continuous_var("x", 0.0, 1.0, 1.0);
    let cy = cont.add_integer_var("y", 1.0, 1.0, 0.0);
    let cz = cont.add_integer_var("z", 1.0, 1.0, 0.0);
    cont.add_le(vec![(cy, 1e16), (cx, 1.0), (cz, -1e16)], 0.5);
    let fb_cont = solve_milp_fallback(&cont).expect("fallback continuous cancelling solve");
    assert_eq!(fb_cont.status, MilpStatus::Optimal);
    assert!((fb_cont.value(cx) - 0.5).abs() < 1e-6);
    assert!((fb_cont.objective_value - 0.5).abs() < 1e-6);
    let best_cont = solve_milp(&cont).expect("best continuous cancelling solve");
    if best_cont.status == MilpStatus::Optimal {
        assert!((best_cont.value(cx) - 0.5).abs() < 1e-6);
        assert!((best_cont.objective_value - 0.5).abs() < 1e-6);
    }

    // Feasible cancelling control: 1e16*y + 0.0*x - 1e16*z <= 0.5 with x = y = z = 1 (true LHS = 0.0).
    let mut feas = MilpModel::new(MilpSense::Minimize);
    let fx = feas.add_integer_var("x", 1.0, 1.0, 1.0);
    let fy = feas.add_integer_var("y", 1.0, 1.0, 0.0);
    let fz = feas.add_integer_var("z", 1.0, 1.0, 0.0);
    feas.add_le(vec![(fy, 1e16), (fx, 0.0), (fz, -1e16)], 0.5);

    let fb_feas = solve_milp_fallback(&feas).expect("fallback feasible cancelling control");
    assert_eq!(fb_feas.status, MilpStatus::Optimal);
    assert!((fb_feas.objective_value - 1.0).abs() < 1e-9);
    let best_feas = solve_milp(&feas).expect("best feasible cancelling control");
    assert_eq!(best_feas.status, MilpStatus::Optimal);
    assert!((best_feas.objective_value - 1.0).abs() < 1e-9);

    // 1e14 scale (below HiGHS's 1e15 large_matrix_value cap) exercises HiGHS directly
    // against exact rational `verify_milp_solution` (old tol would have been ~2000.0!).
    #[cfg(feature = "bundled-highs")]
    {
        let mut h_inf = MilpModel::new(MilpSense::Minimize);
        let hx = h_inf.add_integer_var("x", 1.0, 1.0, 1.0);
        let hy = h_inf.add_integer_var("y", 1.0, 1.0, 0.0);
        let hz = h_inf.add_integer_var("z", 1.0, 1.0, 0.0);
        h_inf.add_le(vec![(hy, 1e14), (hx, 1.0), (hz, -1e14)], 0.5);
        let h_res = solve_milp_highs(&h_inf).expect("HiGHS 1e14 infeasible solve");
        assert_ne!(
            h_res.status,
            MilpStatus::Optimal,
            "HiGHS 1e14 infeasible cancelling row must not verify as Optimal: {h_res:?}"
        );

        let mut h_feas = MilpModel::new(MilpSense::Minimize);
        let hfx = h_feas.add_integer_var("x", 1.0, 1.0, 1.0);
        let hfy = h_feas.add_integer_var("y", 1.0, 1.0, 0.0);
        let hfz = h_feas.add_integer_var("z", 1.0, 1.0, 0.0);
        h_feas.add_le(vec![(hfy, 1e14), (hfx, 0.0), (hfz, -1e14)], 0.5);
        let hf_res = solve_milp_highs(&h_feas).expect("HiGHS 1e14 feasible control");
        assert_eq!(hf_res.status, MilpStatus::Optimal);
        assert!((hf_res.objective_value - 1.0).abs() < 1e-9);
    }
}

#[test]
fn lrat_verifier_handles_sparse_huge_literals_without_oom() {
    // Forged proof step containing literal i32::MAX must return Err cleanly (no OOM).
    let base = CnfFormula {
        num_vars: 1,
        clauses: vec![vec![1], vec![-1]],
    };
    let forged = LratProof {
        steps: vec![LratStep {
            id: 3,
            clause: vec![i32::MAX],
            hints: vec![1, 2],
        }],
    };
    assert!(verify_lrat(&base, &forged).is_err());

    // Valid sparse proof using i32::MAX and -i32::MAX verifies in O(1) memory.
    let sparse_f = CnfFormula {
        num_vars: i32::MAX as usize,
        clauses: vec![vec![i32::MAX], vec![-i32::MAX]],
    };
    let sparse_proof = LratProof {
        steps: vec![LratStep {
            id: 3,
            clause: vec![],
            hints: vec![1, 2],
        }],
    };
    verify_lrat(&sparse_f, &sparse_proof)
        .expect("sparse LRAT proof with i32::MAX must verify cleanly without OOM");

    // Inflated formula.num_vars must not drive allocation size.
    let inflated_f = CnfFormula {
        num_vars: usize::MAX,
        clauses: vec![vec![1], vec![-1]],
    };
    let ok_proof = LratProof {
        steps: vec![LratStep {
            id: 3,
            clause: vec![],
            hints: vec![1, 2],
        }],
    };
    verify_lrat(&inflated_f, &ok_proof)
        .expect("inflated num_vars must not OOM in verify_lrat");
}

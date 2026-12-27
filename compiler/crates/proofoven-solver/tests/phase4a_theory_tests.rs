use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_traits::Zero;
use proofoven_solver::{
    ArithConstraint, FpPoly, GroebnerResult, LinExpr, LraResult, Monomial, QfFfResult, Rat,
    SolverBudget, UfConstraint, UfTerm, UfliaResult, UniquenessResult, check_qfff_uniqueness,
    groebner_basis, solve_lra, solve_qfff, solve_uflia, univariate_roots,
};

// ============================================================================
// QF_LRA Tests
// ============================================================================

#[test]
fn lra_feasible_polytope_with_strict_and_nonstrict_inequalities() {
    // 0 < x, 0 < y, x + y < 1, 2*x - y >= 1/2
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let constraints = vec![
        ArithConstraint::gt(x.clone(), LinExpr::from_int(0)),
        ArithConstraint::gt(y.clone(), LinExpr::from_int(0)),
        ArithConstraint::lt(x.add(&y), LinExpr::from_int(1)),
        ArithConstraint::ge(
            x.scale(&Rat::from_int(2)).sub(&y),
            LinExpr::constant(Rat::from_ratio(1, 2)),
        ),
    ];

    let res = solve_lra(&constraints, SolverBudget::default());
    let LraResult::Sat(model) = res else {
        panic!("expected Sat, got {res:?}");
    };
    for c in &constraints {
        assert!(c.is_satisfied(&model), "constraint {c:?} failed on {model:?}");
    }
    assert!(model["x"] > Rat::zero());
    assert!(model["y"] > Rat::zero());
    assert!(&model["x"] + &model["y"] < Rat::one());
}

#[test]
fn lra_infeasible_polytope_and_strict_contradiction() {
    // x + y <= 1, x >= 1, y >= 1 => UNSAT
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let unsat_sys = vec![
        ArithConstraint::le(x.add(&y), LinExpr::from_int(1)),
        ArithConstraint::ge(x.clone(), LinExpr::from_int(1)),
        ArithConstraint::ge(y.clone(), LinExpr::from_int(1)),
    ];
    assert!(matches!(
        solve_lra(&unsat_sys, SolverBudget::default()),
        LraResult::Unsat(_)
    ));

    // Strict contradiction: x + y < 2, x >= 1, y >= 1 => UNSAT
    let strict_unsat = vec![
        ArithConstraint::lt(x.add(&y), LinExpr::from_int(2)),
        ArithConstraint::ge(x, LinExpr::from_int(1)),
        ArithConstraint::ge(y, LinExpr::from_int(1)),
    ];
    assert!(matches!(
        solve_lra(&strict_unsat, SolverBudget::default()),
        LraResult::Unsat(_)
    ));
}

#[test]
fn lra_tight_equality_and_unbounded_system() {
    // 2*x + y == 3, x - 2*y == 0 => exact unique solution x = 6/5, y = 3/5
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let tight = vec![
        ArithConstraint::eq(x.scale(&Rat::from_int(2)).add(&y), LinExpr::from_int(3)),
        ArithConstraint::eq(x.sub(&y.scale(&Rat::from_int(2))), LinExpr::from_int(0)),
    ];
    let LraResult::Sat(model) = solve_lra(&tight, SolverBudget::default()) else {
        panic!("expected Sat for tight linear equality system");
    };
    assert_eq!(model["x"], Rat::from_ratio(6, 5));
    assert_eq!(model["y"], Rat::from_ratio(3, 5));

    // Unbounded system: x - y >= 10, y >= 5 (no upper bounds)
    let unbounded = vec![
        ArithConstraint::ge(x.sub(&y), LinExpr::from_int(10)),
        ArithConstraint::ge(y, LinExpr::from_int(5)),
    ];
    let LraResult::Sat(u_model) = solve_lra(&unbounded, SolverBudget::default()) else {
        panic!("expected Sat for unbounded feasible system");
    };
    for c in &unbounded {
        assert!(c.is_satisfied(&u_model));
    }
}

// ============================================================================
// QF_UFLIA Tests
// ============================================================================

#[test]
fn uflia_integer_branch_and_bound_unsat_vs_lra_sat() {
    // 2*x == 3 is SAT over Q (x = 3/2) but UNSAT over Z!
    let c = vec![ArithConstraint::eq(
        LinExpr::term("x", Rat::from_int(2)),
        LinExpr::from_int(3),
    )];

    let lra_res = solve_lra(&c, SolverBudget::default());
    let LraResult::Sat(lra_model) = lra_res else {
        panic!("expected LRA Sat, got {lra_res:?}");
    };
    assert_eq!(lra_model["x"], Rat::from_ratio(3, 2));

    let uflia_res = solve_uflia(&c, &[], &["x".to_string()], SolverBudget::default());
    assert!(
        matches!(uflia_res, UfliaResult::Unsat(_)),
        "expected UFLIA Unsat over integers, got {uflia_res:?}"
    );
}

#[test]
fn uflia_integer_branch_and_bound_feasible_model() {
    // 2*x + 2*y >= 3, x <= 1, y <= 1, x >= 0, y >= 0, x, y in Z => x=1, y=1
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let arith = vec![
        ArithConstraint::ge(
            x.scale(&Rat::from_int(2)).add(&y.scale(&Rat::from_int(2))),
            LinExpr::from_int(3),
        ),
        ArithConstraint::le(x.clone(), LinExpr::from_int(1)),
        ArithConstraint::le(y.clone(), LinExpr::from_int(1)),
        ArithConstraint::ge(x, LinExpr::from_int(0)),
        ArithConstraint::ge(y, LinExpr::from_int(0)),
    ];
    let int_vars = vec!["x".to_string(), "y".to_string()];
    let res = solve_uflia(&arith, &[], &int_vars, SolverBudget::default());
    let UfliaResult::Sat(model) = res else {
        panic!("expected Sat, got {res:?}");
    };
    assert!(model.verify(&arith, &[], &int_vars));
    assert_eq!(model.arith["x"], Rat::from_int(1));
    assert_eq!(model.arith["y"], Rat::from_int(1));
}

#[test]
fn uflia_euf_congruence_conflict() {
    // a == b, f(a) != f(b) => UNSAT
    let a = UfTerm::var("a");
    let b = UfTerm::var("b");
    let fa = UfTerm::app("f", vec![a.clone()]);
    let fb = UfTerm::app("f", vec![b.clone()]);
    let uf = vec![UfConstraint::Eq(a, b), UfConstraint::Ne(fa, fb)];

    let res = solve_uflia(&[], &uf, &[], SolverBudget::default());
    assert!(
        matches!(res, UfliaResult::Unsat(_)),
        "expected EUF congruence conflict UNSAT, got {res:?}"
    );
}

#[test]
fn uflia_nelson_oppen_combined_unsat_and_sat() {
    // Combined UNSAT: x <= y, y <= x, f(x) != f(y)
    let x_lin = LinExpr::var("x");
    let y_lin = LinExpr::var("y");
    let arith_unsat = vec![
        ArithConstraint::le(x_lin.clone(), y_lin.clone()),
        ArithConstraint::le(y_lin.clone(), x_lin.clone()),
    ];
    let uf = vec![UfConstraint::Ne(
        UfTerm::app("f", vec![UfTerm::var("x")]),
        UfTerm::app("f", vec![UfTerm::var("y")]),
    )];
    let int_vars = vec!["x".to_string(), "y".to_string()];

    let res_unsat = solve_uflia(&arith_unsat, &uf, &int_vars, SolverBudget::default());
    assert!(
        matches!(res_unsat, UfliaResult::Unsat(_)),
        "expected Nelson-Oppen UNSAT, got {res_unsat:?}"
    );

    // Combined SAT: x >= 0, y >= 0, x + y <= 3, f(x) != f(y) => must force x != y!
    let arith_sat = vec![
        ArithConstraint::ge(x_lin.clone(), LinExpr::from_int(0)),
        ArithConstraint::ge(y_lin.clone(), LinExpr::from_int(0)),
        ArithConstraint::le(x_lin.add(&y_lin), LinExpr::from_int(3)),
    ];
    let res_sat = solve_uflia(&arith_sat, &uf, &int_vars, SolverBudget::default());
    let UfliaResult::Sat(model) = res_sat else {
        panic!("expected Nelson-Oppen SAT, got {res_sat:?}");
    };
    assert!(model.verify(&arith_sat, &uf, &int_vars));
    assert!(model.arith["x"].is_integer());
    assert!(model.arith["y"].is_integer());
    assert_ne!(model.arith["x"], model.arith["y"]);
}

#[test]
fn uflia_euf_entails_arith_equality_unsat() {
    // a == b, f(a) == x, f(b) == y, x < y => UNSAT via EUF -> LIA propagation
    let a = UfTerm::var("a");
    let b = UfTerm::var("b");
    let uf = vec![
        UfConstraint::Eq(a.clone(), b.clone()),
        UfConstraint::Eq(UfTerm::app("f", vec![a]), UfTerm::var("x")),
        UfConstraint::Eq(UfTerm::app("f", vec![b]), UfTerm::var("y")),
    ];
    let arith = vec![ArithConstraint::lt(LinExpr::var("x"), LinExpr::var("y"))];
    let res = solve_uflia(&arith, &uf, &["x".into(), "y".into()], SolverBudget::default());
    assert!(matches!(res, UfliaResult::Unsat(_)));
}

// ============================================================================
// QF_FF Tests
// ============================================================================

#[test]
fn qfff_mimc_cube_unique_witness_over_prime_field() {
    // p = 101 (p - 1 = 100, gcd(3, 100) = 1 => x -> x^3 is a bijection over F_101!)
    // Constraint: x^3 + 7 - y == 0, with public y = 34 (3^3 + 7 = 34 => unique x = 3).
    let p = BigInt::from(101);
    let x = FpPoly::var("x", p.clone());
    let y = FpPoly::var("y", p.clone());
    let c = FpPoly::from_i64(7, p.clone());
    let poly = x.pow(3).add(&c).sub(&y);

    let mut public_assign = BTreeMap::new();
    public_assign.insert("y".to_string(), BigInt::from(34));

    let res = check_qfff_uniqueness(
        &[poly.clone()],
        &public_assign,
        &["x".to_string()],
        &p,
        SolverBudget::default(),
    );
    let UniquenessResult::Unique(w) = res else {
        panic!("expected Unique witness for MiMC cube, got {res:?}");
    };
    assert_eq!(w["x"], BigInt::from(3));

    // Also verify with a large 31-bit prime p = 1_000_000_007 (gcd(3, p-1) == 1).
    let big_p = BigInt::from(1_000_000_007u64);
    let bx = FpPoly::var("x", big_p.clone());
    let by = FpPoly::var("y", big_p.clone());
    let bc = FpPoly::from_i64(42, big_p.clone());
    let bpoly = bx.pow(3).add(&bc).sub(&by);
    let target_x = BigInt::from(123_456u64);
    let target_y = (&target_x * &target_x * &target_x + BigInt::from(42)) % &big_p;

    let mut big_pub = BTreeMap::new();
    big_pub.insert("y".to_string(), target_y);
    let big_res = check_qfff_uniqueness(
        &[bpoly],
        &big_pub,
        &["x".to_string()],
        &big_p,
        SolverBudget::default(),
    );
    let UniquenessResult::Unique(bw) = big_res else {
        panic!("expected Unique witness over large prime, got {big_res:?}");
    };
    assert_eq!(bw["x"], target_x);
}

#[test]
fn qfff_quadratic_underconstrained_dual_witnesses() {
    // x^2 - y == 0 mod 101 with public y = 4 => dual witnesses x = 2 and x = 99!
    let p = BigInt::from(101);
    let x = FpPoly::var("x", p.clone());
    let y = FpPoly::var("y", p.clone());
    let poly = x.pow(2).sub(&y);

    let mut public_assign = BTreeMap::new();
    public_assign.insert("y".to_string(), BigInt::from(4));

    let res = check_qfff_uniqueness(
        &[poly.clone()],
        &public_assign,
        &["x".to_string()],
        &p,
        SolverBudget::default(),
    );
    let UniquenessResult::NonUnique { witness1, witness2 } = res else {
        panic!("expected NonUnique dual witnesses, got {res:?}");
    };
    assert_ne!(witness1["x"], witness2["x"]);

    for w in [&witness1, &witness2] {
        let mut full = public_assign.clone();
        full.insert("x".to_string(), w["x"].clone());
        assert!(poly.eval(&full).is_zero());
    }
}

#[test]
fn qfff_inconsistent_nonlinear_systems_unsat() {
    // 1) x^2 + 1 == 0 over F_7 (-1 is a quadratic non-residue mod 7).
    let p7 = BigInt::from(7);
    let x7 = FpPoly::var("x", p7.clone());
    let no_root = x7.pow(2).add(&FpPoly::from_i64(1, p7.clone()));
    assert_eq!(
        solve_qfff(&[no_root], &p7, SolverBudget::default()),
        QfFfResult::Unsat
    );

    // 2) x * y - 1 == 0, x == 0 over F_101 => Gröbner basis contains `1` (Hilbert Nullstellensatz).
    let p101 = BigInt::from(101);
    let x = FpPoly::var("x", p101.clone());
    let y = FpPoly::var("y", p101.clone());
    let one = FpPoly::from_i64(1, p101.clone());
    let polys = vec![x.mul(&y).sub(&one), x];

    let gb = groebner_basis(&polys, &p101, SolverBudget::default());
    let GroebnerResult::Basis(basis) = gb else {
        panic!("expected Basis([1]), got {gb:?}");
    };
    assert_eq!(basis.len(), 1);
    assert!(basis[0].is_nonzero_constant());
    assert_eq!(
        solve_qfff(&polys, &p101, SolverBudget::default()),
        QfFfResult::Unsat
    );
}

#[test]
fn qfff_multivariate_nonlinear_r1cs_solve_and_univariate_roots() {
    // 2-variable triangular nonlinear system over F_97:
    //   x^2 - 9 == 0       (roots: 3, 94)
    //   y - x^3 - 2*x == 0
    let p = BigInt::from(97);
    let x = FpPoly::var("x", p.clone());
    let y = FpPoly::var("y", p.clone());
    let p1 = x.pow(2).sub(&FpPoly::from_i64(9, p.clone()));
    let p2 = y.sub(&x.pow(3)).sub(&x.scale(&BigInt::from(2)));
    let polys = vec![p1, p2];

    let QfFfResult::Sat(model) = solve_qfff(&polys, &p, SolverBudget::default()) else {
        panic!("expected Sat for triangular nonlinear R1CS");
    };
    for poly in &polys {
        assert!(poly.eval(&model).is_zero());
    }

    // Direct Cantor-Zassenhaus test: (x - 1)(x - 5)(x - 17)(x - 42) mod 97.
    let mut u = FpPoly::from_i64(1, p.clone());
    for r in [1i64, 5, 17, 42] {
        u = u.mul(&x.sub(&FpPoly::from_i64(r, p.clone())));
    }
    let (_, coeffs) = u.as_univariate().expect("univariate");
    let roots = univariate_roots(&coeffs, &p, 1_000).expect("roots found");
    assert_eq!(
        roots,
        vec![
            BigInt::from(1),
            BigInt::from(5),
            BigInt::from(17),
            BigInt::from(42),
        ]
    );
}

#[test]
fn qfff_budget_cap_terminates_cleanly_with_unknown() {
    let p = BigInt::from(101);
    // Degree-20 polynomial with max_degree = 4 => must immediately return BudgetExceeded / Unknown.
    let mut m_x20 = BTreeMap::new();
    m_x20.insert("x".to_string(), 20);
    let mut m_y20 = BTreeMap::new();
    m_y20.insert("y".to_string(), 20);
    let high_deg = FpPoly::from_terms(
        vec![
            (Monomial(m_x20), BigInt::from(1)),
            (Monomial(m_y20), BigInt::from(1)),
            (Monomial::one(), BigInt::from(1)),
        ],
        p.clone(),
    );

    let tight_budget = SolverBudget::new(10, 10, 4, 16);
    assert_eq!(
        groebner_basis(&[high_deg.clone()], &p, tight_budget),
        GroebnerResult::BudgetExceeded
    );
    assert_eq!(
        solve_qfff(&[high_deg], &p, tight_budget),
        QfFfResult::Unknown
    );
}

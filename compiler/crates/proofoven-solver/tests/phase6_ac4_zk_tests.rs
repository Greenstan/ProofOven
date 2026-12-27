use std::collections::BTreeMap;
use std::str::FromStr;
use std::time::Instant;

use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_solver::{Ac4Result, FpPoly, SolverBudget, solve_ac4_linear_first};

const BN254_PRIME_STR: &str =
    "21888242871839275222246405745257275088548364400416034343698204186575808495617";

fn bn254_prime() -> BigInt {
    BigInt::from_str(BN254_PRIME_STR).expect("valid BN254 prime")
}

fn verify_all_constraints(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    witness: &BTreeMap<String, BigInt>,
) {
    let mut full = witness.clone();
    for (k, v) in public_assign {
        full.insert(k.clone(), v.clone());
    }
    for (idx, p) in polys.iter().enumerate() {
        let val = p.eval(&full);
        assert!(
            val.is_zero(),
            "constraint {idx} NOT satisfied (eval={val}) under witness={witness:?}, public={public_assign:?}"
        );
    }
}

// ============================================================================
// 1. Safe Uniquely-Determined Circuits (0 False Positives)
// ============================================================================

#[test]
fn safe_uniquely_determined_linear_and_range_checked_circuits() {
    let p = BigInt::from(97);

    // Circuit A: 4-bit binary decomposition WITH complete boolean range checks on all 4 bits!
    // out = b0 + 2*b1 + 4*b2 + 8*b3, with b_i*(b_i - 1) == 0 for i = 0..4.
    let out = FpPoly::var("out", p.clone());
    let b0 = FpPoly::var("b0", p.clone());
    let b1 = FpPoly::var("b1", p.clone());
    let b2 = FpPoly::var("b2", p.clone());
    let b3 = FpPoly::var("b3", p.clone());
    let one = FpPoly::from_i64(1, p.clone());

    let lin = b0
        .add(&b1.scale(&BigInt::from(2)))
        .add(&b2.scale(&BigInt::from(4)))
        .add(&b3.scale(&BigInt::from(8)))
        .sub(&out);

    let polys = vec![
        lin,
        b0.mul(&b0.sub(&one)),
        b1.mul(&b1.sub(&one)),
        b2.mul(&b2.sub(&one)),
        b3.mul(&b3.sub(&one)),
    ];

    let mut pub_in = BTreeMap::new();
    pub_in.insert("out".to_string(), BigInt::from(11)); // 11 = 1 + 2 + 0 + 8 => (1, 1, 0, 1)
    let priv_vars: Vec<String> = ["b0", "b1", "b2", "b3"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();

    let res = solve_ac4_linear_first(&polys, &pub_in, &priv_vars, &p, SolverBudget::default());
    match res {
        Ac4Result::UniquelyDetermined { solved_vars, .. } => {
            assert_eq!(solved_vars["b0"], BigInt::from(1));
            assert_eq!(solved_vars["b1"], BigInt::from(1));
            assert_eq!(solved_vars["b2"], BigInt::from(0));
            assert_eq!(solved_vars["b3"], BigInt::from(1));
            verify_all_constraints(&polys, &pub_in, &solved_vars);
        }
        other => panic!("expected UniquelyDetermined for complete 4-bit range check, got {other:?}"),
    }

    // Circuit B: Cascade where linear elimination triggers nonlinear-to-linear collapse!
    // w0 - pub_x == 0, w1 - (3*w0 + 5) == 0, y - w1^3 == 0, z - (2*y + w0) == 0
    let p_bn = bn254_prime();
    let pub_x = FpPoly::var("pub_x", p_bn.clone());
    let w0 = FpPoly::var("w0", p_bn.clone());
    let w1 = FpPoly::var("w1", p_bn.clone());
    let y = FpPoly::var("y", p_bn.clone());
    let z = FpPoly::var("z", p_bn.clone());
    let cascade = vec![
        w0.sub(&pub_x),
        w1.sub(&w0.scale(&BigInt::from(3)).add(&FpPoly::from_i64(5, p_bn.clone()))),
        y.sub(&w1.pow(3)),
        z.sub(&y.scale(&BigInt::from(2)).add(&w0)),
    ];
    let mut pub_b = BTreeMap::new();
    pub_b.insert("pub_x".to_string(), BigInt::from(7));
    let priv_b: Vec<String> = ["w0", "w1", "y", "z"].iter().map(|s| (*s).to_string()).collect();

    let res_b = solve_ac4_linear_first(&cascade, &pub_b, &priv_b, &p_bn, SolverBudget::default());
    match res_b {
        Ac4Result::UniquelyDetermined {
            solved_vars,
            linear_eliminated_count,
            nonlinear_core_size,
        } => {
            assert_eq!(linear_eliminated_count, 4);
            assert_eq!(nonlinear_core_size, 0);
            assert_eq!(solved_vars["w0"], BigInt::from(7));
            assert_eq!(solved_vars["w1"], BigInt::from(26));
            assert_eq!(solved_vars["y"], BigInt::from(26i64 * 26 * 26));
            assert_eq!(solved_vars["z"], BigInt::from(2 * 26i64 * 26 * 26 + 7));
            verify_all_constraints(&cascade, &pub_b, &solved_vars);
        }
        other => panic!("expected UniquelyDetermined cascade over BN254, got {other:?}"),
    }
}

// ============================================================================
// 2. Under-Constrained Circuits (Two Concretely Verified Distinct Witnesses)
// ============================================================================

#[test]
fn underconstrained_missing_range_check_produces_two_distinct_valid_witnesses() {
    let p = BigInt::from(97);
    let out = FpPoly::var("out", p.clone());
    let b0 = FpPoly::var("b0", p.clone());
    let b1 = FpPoly::var("b1", p.clone());
    let b2 = FpPoly::var("b2", p.clone());
    let b3 = FpPoly::var("b3", p.clone());
    let one = FpPoly::from_i64(1, p.clone());

    // BUG: missing `b3*(b3 - 1) == 0` range check!
    let lin = b0
        .add(&b1.scale(&BigInt::from(2)))
        .add(&b2.scale(&BigInt::from(4)))
        .add(&b3.scale(&BigInt::from(8)))
        .sub(&out);
    let polys = vec![
        lin,
        b0.mul(&b0.sub(&one)),
        b1.mul(&b1.sub(&one)),
        b2.mul(&b2.sub(&one)),
    ];

    let mut pub_in = BTreeMap::new();
    pub_in.insert("out".to_string(), BigInt::from(5));
    let priv_vars: Vec<String> = ["b0", "b1", "b2", "b3"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();

    match solve_ac4_linear_first(&polys, &pub_in, &priv_vars, &p, SolverBudget::default()) {
        Ac4Result::UnderConstrained {
            free_vars,
            witness_1,
            witness_2,
        } => {
            assert!(!free_vars.is_empty());
            assert_ne!(witness_1, witness_2, "witnesses must be distinct");
            verify_all_constraints(&polys, &pub_in, &witness_1);
            verify_all_constraints(&polys, &pub_in, &witness_2);
        }
        other => panic!("expected UnderConstrained for missing range check, got {other:?}"),
    }
}

#[test]
fn underconstrained_quadratic_multi_root_aux_witness_and_zkbugs_missing_selector() {
    let p = bn254_prime();

    // Case 1: Quadratic multi-root `x^2 == 1` over 254-bit BN254 prime (`x = 1` vs `x = p - 1`).
    let x = FpPoly::var("x", p.clone());
    let one = FpPoly::from_i64(1, p.clone());
    let quad_polys = vec![x.mul(&x).sub(&one)];
    match solve_ac4_linear_first(
        &quad_polys,
        &BTreeMap::new(),
        &["x".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            free_vars,
            witness_1,
            witness_2,
        } => {
            assert!(free_vars.contains(&"x".to_string()));
            assert_ne!(witness_1["x"], witness_2["x"]);
            verify_all_constraints(&quad_polys, &BTreeMap::new(), &witness_1);
            verify_all_constraints(&quad_polys, &BTreeMap::new(), &witness_2);
            let mut roots = vec![witness_1["x"].clone(), witness_2["x"].clone()];
            roots.sort();
            assert_eq!(roots, vec![BigInt::one(), &p - BigInt::one()]);
        }
        other => panic!("expected UnderConstrained for x^2 == 1 over BN254, got {other:?}"),
    }

    // Case 2: Unconstrained auxiliary witness `aux` alongside uniquely determined `w`.
    let w = FpPoly::var("w", p.clone());
    let pub_v = FpPoly::var("pub_v", p.clone());
    let aux_polys = vec![w.sub(&pub_v)];
    let mut pub_a = BTreeMap::new();
    pub_a.insert("pub_v".to_string(), BigInt::from(12345));
    match solve_ac4_linear_first(
        &aux_polys,
        &pub_a,
        &["w".to_string(), "aux".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            free_vars,
            witness_1,
            witness_2,
        } => {
            assert_eq!(free_vars, vec!["aux".to_string()]);
            assert_eq!(witness_1["w"], BigInt::from(12345));
            assert_eq!(witness_2["w"], BigInt::from(12345));
            assert_ne!(witness_1["aux"], witness_2["aux"]);
            verify_all_constraints(&aux_polys, &pub_a, &witness_1);
            verify_all_constraints(&aux_polys, &pub_a, &witness_2);
        }
        other => panic!("expected UnderConstrained for unconstrained aux, got {other:?}"),
    }

    // Case 3: zkbugs-style missing selector constraint!
    // Selector `s` is boolean (`s*(s-1) == 0`) and gates `s * (secret - pub_target) == 0`,
    // but circuit forgot to constrain `s == 1`, so setting `s = 0` allows ANY `secret`!
    let s = FpPoly::var("s", p.clone());
    let secret = FpPoly::var("secret", p.clone());
    let pub_target = FpPoly::var("pub_target", p.clone());
    let zkbug_polys = vec![
        s.mul(&s.sub(&one)),
        s.mul(&secret.sub(&pub_target)),
    ];
    let mut pub_z = BTreeMap::new();
    pub_z.insert("pub_target".to_string(), BigInt::from(42));
    match solve_ac4_linear_first(
        &zkbug_polys,
        &pub_z,
        &["s".to_string(), "secret".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            free_vars,
            witness_1,
            witness_2,
        } => {
            assert!(!free_vars.is_empty());
            assert_ne!(witness_1, witness_2);
            verify_all_constraints(&zkbug_polys, &pub_z, &witness_1);
            verify_all_constraints(&zkbug_polys, &pub_z, &witness_2);
        }
        other => panic!("expected UnderConstrained for zkbugs missing selector, got {other:?}"),
    }
}

// ============================================================================
// 3. Over-Constrained Inconsistent Circuits (UNSAT Detection)
// ============================================================================

#[test]
fn overconstrained_linear_and_nonlinear_contradictions_return_unsat() {
    let p = BigInt::from(101);
    let x = FpPoly::var("x", p.clone());
    let y = FpPoly::var("y", p.clone());

    // Case 1: Linear contradiction `x + y == 5` and `x + y == 6`.
    let lin_unsat = vec![
        x.add(&y).sub(&FpPoly::from_i64(5, p.clone())),
        x.add(&y).sub(&FpPoly::from_i64(6, p.clone())),
    ];
    match solve_ac4_linear_first(
        &lin_unsat,
        &BTreeMap::new(),
        &["x".to_string(), "y".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::OverConstrainedUnsat {
            unsat_row_indices,
            proof_summary,
        } => {
            assert!(unsat_row_indices.contains(&0) && unsat_row_indices.contains(&1));
            assert!(!proof_summary.is_empty());
        }
        other => panic!("expected OverConstrainedUnsat for x+y=5, x+y=6, got {other:?}"),
    }

    // Case 2: Nonlinear contradiction after linear elimination (`x=2, y=3, x*y=10`).
    let post_lin_unsat = vec![
        x.sub(&FpPoly::from_i64(2, p.clone())),
        y.sub(&FpPoly::from_i64(3, p.clone())),
        x.mul(&y).sub(&FpPoly::from_i64(10, p.clone())),
    ];
    match solve_ac4_linear_first(
        &post_lin_unsat,
        &BTreeMap::new(),
        &["x".to_string(), "y".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::OverConstrainedUnsat {
            unsat_row_indices, ..
        } => {
            assert!(unsat_row_indices.contains(&2));
        }
        other => panic!("expected OverConstrainedUnsat after linear substitution, got {other:?}"),
    }

    // Case 3: Pure nonlinear UNSAT (`x^2 == 3 mod 7`; quadratic residues mod 7 are {0,1,2,4}).
    let p7 = BigInt::from(7);
    let x7 = FpPoly::var("x", p7.clone());
    let qnr_unsat = vec![x7.mul(&x7).sub(&FpPoly::from_i64(3, p7.clone()))];
    match solve_ac4_linear_first(
        &qnr_unsat,
        &BTreeMap::new(),
        &["x".to_string()],
        &p7,
        SolverBudget::default(),
    ) {
        Ac4Result::OverConstrainedUnsat {
            unsat_row_indices, ..
        } => {
            assert_eq!(unsat_row_indices, vec![0]);
        }
        other => panic!("expected OverConstrainedUnsat for x^2 == 3 mod 7, got {other:?}"),
    }
}

// ============================================================================
// 4. Degenerate Edge Cases & 254-Bit BN254 Prime
// ============================================================================

#[test]
fn degenerate_edge_cases_zero_rows_rank_deficient_and_bn254() {
    let p = bn254_prime();

    // Zero rows, zero private vars => UniquelyDetermined (empty).
    match solve_ac4_linear_first(&[], &BTreeMap::new(), &[], &p, SolverBudget::default()) {
        Ac4Result::UniquelyDetermined {
            solved_vars,
            linear_eliminated_count,
            nonlinear_core_size,
        } => {
            assert!(solved_vars.is_empty());
            assert_eq!(linear_eliminated_count, 0);
            assert_eq!(nonlinear_core_size, 0);
        }
        other => panic!("expected empty UniquelyDetermined, got {other:?}"),
    }

    // Zero rows + 1 private var => UnderConstrained.
    let zero_polys = vec![FpPoly::zero(p.clone())];
    match solve_ac4_linear_first(
        &zero_polys,
        &BTreeMap::new(),
        &["free_x".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            free_vars,
            witness_1,
            witness_2,
        } => {
            assert_eq!(free_vars, vec!["free_x".to_string()]);
            assert_ne!(witness_1, witness_2);
            verify_all_constraints(&zero_polys, &BTreeMap::new(), &witness_1);
            verify_all_constraints(&zero_polys, &BTreeMap::new(), &witness_2);
        }
        other => panic!("expected UnderConstrained on zero-row circuit, got {other:?}"),
    }

    // Rank-deficient linear system over BN254:
    // x + 2*y + 3*z == 10, 2*x + 4*y + 6*z == 20, x + y + z == 4
    // (rank 2 with 3 variables => 1 degree of freedom!).
    let x = FpPoly::var("x", p.clone());
    let y = FpPoly::var("y", p.clone());
    let z = FpPoly::var("z", p.clone());
    let r1 = x
        .add(&y.scale(&BigInt::from(2)))
        .add(&z.scale(&BigInt::from(3)))
        .sub(&FpPoly::from_i64(10, p.clone()));
    let r2 = r1.scale(&BigInt::from(2));
    let r3 = x.add(&y).add(&z).sub(&FpPoly::from_i64(4, p.clone()));
    let rank_def = vec![FpPoly::zero(p.clone()), r1, r2, r3];

    match solve_ac4_linear_first(
        &rank_def,
        &BTreeMap::new(),
        &["x".to_string(), "y".to_string(), "z".to_string()],
        &p,
        SolverBudget::default(),
    ) {
        Ac4Result::UnderConstrained {
            free_vars,
            witness_1,
            witness_2,
        } => {
            assert_eq!(free_vars.len(), 1);
            assert_ne!(witness_1, witness_2);
            verify_all_constraints(&rank_def, &BTreeMap::new(), &witness_1);
            verify_all_constraints(&rank_def, &BTreeMap::new(), &witness_2);
        }
        other => panic!("expected UnderConstrained on rank-deficient BN254 system, got {other:?}"),
    }
}

// ============================================================================
// 5. Scaling Test: 2,000-Constraint Linear-Dominant BN254 Circuit (< 1.0 s)
// ============================================================================

#[test]
fn scaling_2000_constraint_linear_dominant_bn254_circuit_under_1s() {
    let p = bn254_prime();
    let n_linear = 1_995usize;
    let n_quad = 5usize; // Total = 2,000 constraints!

    // Build a 2,000-constraint BN254 circuit:
    //   Row 0:      w_0 - pub_in == 0
    //   Row 1..1995: w_i - (3 * w_{i-1} + i) == 0   (sparse linear chain)
    //   Row 1995..2000: q_k - w_{1990+k}^2 == 0     (5 quadratic constraints collapsing to linear!)
    let mut polys: Vec<FpPoly> = Vec::with_capacity(n_linear + n_quad);
    let mut priv_vars: Vec<String> = Vec::with_capacity(n_linear + n_quad);

    let pub_in = FpPoly::var("pub_in", p.clone());
    let w0 = FpPoly::var("w_0", p.clone());
    polys.push(w0.sub(&pub_in));
    priv_vars.push("w_0".to_string());

    for i in 1..n_linear {
        let prev = FpPoly::var(format!("w_{}", i - 1), p.clone());
        let cur = FpPoly::var(format!("w_{i}"), p.clone());
        let c_i = FpPoly::from_i64(i as i64, p.clone());
        polys.push(cur.sub(&prev.scale(&BigInt::from(3)).add(&c_i)));
        priv_vars.push(format!("w_{i}"));
    }

    for k in 0..n_quad {
        let src = FpPoly::var(format!("w_{}", n_linear - n_quad + k), p.clone());
        let qk = FpPoly::var(format!("q_{k}"), p.clone());
        polys.push(qk.sub(&src.mul(&src)));
        priv_vars.push(format!("q_{k}"));
    }
    assert_eq!(polys.len(), 2_000);

    let mut public_assign = BTreeMap::new();
    public_assign.insert("pub_in".to_string(), BigInt::from(17));

    let start = Instant::now();
    let res = solve_ac4_linear_first(&polys, &public_assign, &priv_vars, &p, SolverBudget::default());
    let elapsed = start.elapsed();
    let elapsed_ms = elapsed.as_secs_f64() * 1000.0;

    match res {
        Ac4Result::UniquelyDetermined {
            solved_vars,
            linear_eliminated_count,
            nonlinear_core_size,
        } => {
            assert_eq!(solved_vars.len(), 2_000);
            assert_eq!(linear_eliminated_count, 2_000);
            assert_eq!(nonlinear_core_size, 0);
            assert_eq!(solved_vars["w_0"], BigInt::from(17));
            verify_all_constraints(&polys, &public_assign, &solved_vars);
        }
        other => panic!("expected UniquelyDetermined on 2,000-constraint circuit, got {other:?}"),
    }

    // Also test a 2,000-constraint circuit with a genuine under-constrained quadratic bug at the end!
    let mut buggy_polys = polys[..1_999].to_vec();
    let mut buggy_priv = priv_vars[..1_999].to_vec();
    let bad_x = FpPoly::var("bad_x", p.clone());
    // `bad_x^2 - w_1994^2 == 0` has TWO roots: `+w_1994` and `-w_1994`!
    let w_last = FpPoly::var("w_1994", p.clone());
    buggy_polys.push(bad_x.mul(&bad_x).sub(&w_last.mul(&w_last)));
    buggy_priv.push("bad_x".to_string());
    assert_eq!(buggy_polys.len(), 2_000);

    let bug_start = Instant::now();
    let bug_res = solve_ac4_linear_first(
        &buggy_polys,
        &public_assign,
        &buggy_priv,
        &p,
        SolverBudget::default(),
    );
    let bug_elapsed = bug_start.elapsed();
    let bug_ms = bug_elapsed.as_secs_f64() * 1000.0;

    match bug_res {
        Ac4Result::UnderConstrained {
            free_vars,
            witness_1,
            witness_2,
        } => {
            assert!(free_vars.contains(&"bad_x".to_string()));
            assert_ne!(witness_1["bad_x"], witness_2["bad_x"]);
            verify_all_constraints(&buggy_polys, &public_assign, &witness_1);
            verify_all_constraints(&buggy_polys, &public_assign, &witness_2);
        }
        other => panic!("expected UnderConstrained on 2,000-constraint buggy circuit, got {other:?}"),
    }

    eprintln!(
        "[AC4 2k-constraint BN254] safe={elapsed_ms:.2}ms, buggy_quad={bug_ms:.2}ms"
    );

    assert!(
        elapsed.as_secs_f64() < 1.0,
        "2,000-constraint safe circuit took {elapsed_ms:.2}ms (must be < 1000ms)"
    );
    assert!(
        bug_elapsed.as_secs_f64() < 1.0,
        "2,000-constraint buggy circuit took {bug_ms:.2}ms (must be < 1000ms)"
    );
}

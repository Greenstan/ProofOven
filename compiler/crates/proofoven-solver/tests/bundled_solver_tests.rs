use std::time::Instant;

use proofoven_solver::{
    BvConstraint, BvExpr, CnfFormula, Lit, MilpModel, MilpSense, MilpStatus, SatResult, bitblast,
    has_bundled_cadical, has_bundled_highs, solve_cnf_best, solve_milp, solve_milp_fallback,
    solve_sat, solver_backend_summary, verify_lrat,
};

#[cfg(feature = "bundled-cadical")]
use proofoven_solver::solve_cnf_cadical;
#[cfg(feature = "bundled-highs")]
use proofoven_solver::solve_milp_highs;

/// Build Pigeonhole Principle CNF PHP(pigeons, holes).
fn pigeonhole_cnf(pigeons: usize, holes: usize) -> CnfFormula {
    let var = |p: usize, h: usize| -> Lit { (p * holes + h + 1) as Lit };
    let mut clauses = Vec::new();
    for p in 0..pigeons {
        clauses.push((0..holes).map(|h| var(p, h)).collect());
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                clauses.push(vec![-var(p1, h), -var(p2, h)]);
            }
        }
    }
    CnfFormula {
        num_vars: pigeons * holes,
        clauses,
    }
}

/// Build the full byte-level AES word-oriented MixColumns branch-number-5 MILP
/// for `rounds` rounds (Mouha et al., 2011):
/// - `16 * rounds` binary byte-activity variables `x[r][c][row]`
/// - `4 * (rounds - 1)` binary MixColumns dummy indicators `d[r][c]`
#[cfg(feature = "bundled-highs")]
fn build_aes_byte_level_milp(rounds: usize) -> MilpModel {
    let mut model = MilpModel::new(MilpSense::Minimize);
    let mut x = vec![vec![vec![0usize; 4]; 4]; rounds];
    for (r, round_cols) in x.iter_mut().enumerate() {
        for (c, col_rows) in round_cols.iter_mut().enumerate() {
            for (row, slot) in col_rows.iter_mut().enumerate() {
                *slot = model.add_binary_var(format!("x_{r}_{c}_{row}"), 1.0);
            }
        }
    }

    // Non-trivial trail: at least 1 active byte in round 0.
    let mut non_trivial = Vec::with_capacity(16);
    for col_rows in &x[0] {
        for &v in col_rows {
            non_trivial.push((v, 1.0));
        }
    }
    model.add_ge(non_trivial, 1.0);

    // ShiftRows + MixColumns MDS branch number 5 between rounds r and r+1.
    for r in 0..(rounds - 1) {
        for c in 0..4 {
            let d = model.add_binary_var(format!("d_{r}_{c}"), 0.0);
            let mut branch_terms = Vec::with_capacity(9);
            for row in 0..4 {
                let in_var = x[r][(c + row) % 4][row];
                let out_var = x[r + 1][c][row];
                branch_terms.push((in_var, 1.0));
                branch_terms.push((out_var, 1.0));
                // d >= in_var and d >= out_var
                model.add_ge(vec![(d, 1.0), (in_var, -1.0)], 0.0);
                model.add_ge(vec![(d, 1.0), (out_var, -1.0)], 0.0);
            }
            branch_terms.push((d, -5.0));
            model.add_ge(branch_terms, 0.0);
        }
    }

    model
}

/// Build the linearized Wide Trail column-level AES MILP (solvable in < 1ms
/// even by the pure-Rust branch-and-bound fallback when `bundled-highs` is disabled).
fn build_aes_column_level_milp(rounds: usize) -> MilpModel {
    assert!(rounds >= 2);
    let mut model = MilpModel::new(MilpSense::Minimize);

    // a[r] in 1..=16: active S-boxes in round r.
    let a: Vec<usize> = (0..rounds)
        .map(|r| model.add_integer_var(format!("a_{r}"), 1.0, 16.0, 1.0))
        .collect();

    // k[r] in 1..=4: active MixColumns columns between round r and r+1,
    // with one-hot binary indicators u[r][m-1] for k[r] == m (m in 1..=4).
    let mut k = Vec::with_capacity(rounds - 1);
    let mut u = Vec::with_capacity(rounds - 1);
    for r in 0..(rounds - 1) {
        let kr = model.add_integer_var(format!("k_{r}"), 1.0, 4.0, 0.0);
        let mut ur = Vec::with_capacity(4);
        let mut sum_one = Vec::with_capacity(4);
        let mut k_def = vec![(kr, -1.0)];
        for m in 1..=4 {
            let um = model.add_binary_var(format!("u_{r}_{m}"), 0.0);
            ur.push(um);
            sum_one.push((um, 1.0));
            k_def.push((um, m as f64));
        }
        model.add_eq(sum_one, 1.0);
        model.add_eq(k_def, 0.0);

        // MDS branch number 5 per active column: a[r] + a[r+1] >= 5 * k[r]
        model.add_ge(vec![(a[r], 1.0), (a[r + 1], 1.0), (kr, -5.0)], 0.0);
        // Each active column has 1..=4 bytes on input and output sides.
        model.add_ge(vec![(a[r], 1.0), (kr, -1.0)], 0.0);
        model.add_le(vec![(a[r], 1.0), (kr, -4.0)], 0.0);
        model.add_ge(vec![(a[r + 1], 1.0), (kr, -1.0)], 0.0);
        model.add_le(vec![(a[r + 1], 1.0), (kr, -4.0)], 0.0);

        k.push(kr);
        u.push(ur);
    }

    // ShiftRows full-column diffusion: a[r] <= k[r-1] * k[r] (linearized via u).
    for r in 1..(rounds - 1) {
        for m in 1..=4 {
            // If k[r-1] == m (u[r-1][m-1] == 1), then a[r] <= m * k[r].
            model.add_le(
                vec![(a[r], 1.0), (k[r], -(m as f64)), (u[r - 1][m - 1], 16.0)],
                16.0,
            );
            // If k[r] == m (u[r][m-1] == 1), then a[r] <= m * k[r-1].
            model.add_le(
                vec![(a[r], 1.0), (k[r - 1], -(m as f64)), (u[r][m - 1], 16.0)],
                16.0,
            );
        }
    }

    // Implied Wide Trail cut across 2-round superbox pairs: k[r] + k[r+2] >= 5.
    for r in 0..rounds.saturating_sub(3) {
        model.add_ge(vec![(k[r], 1.0), (k[r + 2], 1.0)], 5.0);
    }

    model
}

#[test]
fn test_backend_capability_summary() {
    let info = solver_backend_summary();
    assert_eq!(info.has_cadical, has_bundled_cadical());
    assert_eq!(info.has_highs, has_bundled_highs());
    assert_eq!(info.has_cadical, cfg!(feature = "bundled-cadical"));
    assert_eq!(info.has_highs, cfg!(feature = "bundled-highs"));
    assert!(!info.sat_backend.is_empty());
    assert!(!info.milp_backend.is_empty());
    assert!(info.lrat_verifier.contains("LRAT"));
}

#[test]
fn test_sat_parity_3sat_and_pigeonhole_and_qfbv() {
    // 1. Satisfiable 3-SAT
    let sat_3sat = CnfFormula {
        num_vars: 8,
        clauses: vec![
            vec![1, 2, 3],
            vec![-1, 2, -4],
            vec![-2, 3, 5],
            vec![-3, -4, 6],
            vec![1, -5, -6],
            vec![4, 5, -1],
            vec![-2, -3, 4],
            vec![2, -5, 6],
            vec![-1, -4, -6],
            vec![3, 5, 6],
            vec![7, -8, 1],
            vec![-7, 8, -2],
        ],
    };
    let pure_sat = solve_sat(&sat_3sat);
    let best_sat = solve_cnf_best(&sat_3sat);
    match (&pure_sat, &best_sat) {
        (SatResult::Sat(m1), SatResult::Sat(m2)) => {
            assert!(sat_3sat.eval(m1), "pure-Rust 3-SAT model must satisfy formula");
            assert!(sat_3sat.eval(m2), "best SAT backend 3-SAT model must satisfy formula");
        }
        other => panic!("expected both Sat on 3-SAT, got {other:?}"),
    }

    // 2. Unsatisfiable PHP(4,3) and PHP(5,4)
    for (pigeons, holes) in [(4, 3), (5, 4)] {
        let php = pigeonhole_cnf(pigeons, holes);
        let t0 = Instant::now();
        let pure_res = solve_sat(&php);
        let pure_us = t0.elapsed().as_micros();

        let t1 = Instant::now();
        let best_res = solve_cnf_best(&php);
        let best_us = t1.elapsed().as_micros();

        match (&pure_res, &best_res) {
            (SatResult::Unsat(p_pure), SatResult::Unsat(p_best)) => {
                verify_lrat(&php, p_pure).expect("pure-Rust PHP LRAT must verify");
                verify_lrat(&php, p_best).expect("best-backend PHP LRAT must verify");
                eprintln!(
                    "PHP({pigeons},{holes}): pure={pure_us}us ({} steps), best={best_us}us ({} steps)",
                    p_pure.steps.len(),
                    p_best.steps.len()
                );
            }
            other => panic!("expected both Unsat on PHP({pigeons},{holes}), got {other:?}"),
        }

        #[cfg(feature = "bundled-cadical")]
        {
            let cad_res = solve_cnf_cadical(php.num_vars as u32, &php.clauses);
            match cad_res {
                SatResult::Unsat(proof) => {
                    verify_lrat(&php, &proof)
                        .expect("CaDiCaL direct PHP LRAT proof must pass RUP verification");
                }
                other => panic!("expected CaDiCaL Unsat on PHP({pigeons},{holes}), got {other:?}"),
            }
        }
    }

    // 3. QF_BV SAT instance: (x + y == 42) && ((x ^ y) == 20)
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let bv_sat_constraints = vec![
        BvConstraint::Eq(
            BvExpr::Add(Box::new(x.clone()), Box::new(y.clone())),
            BvExpr::Const(42, 8),
        ),
        BvConstraint::Eq(
            BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone())),
            BvExpr::Const(20, 8),
        ),
    ];
    let (bv_sat_cnf, bv_map) = bitblast(&bv_sat_constraints).expect("bitblast SAT QF_BV");
    match (solve_sat(&bv_sat_cnf), solve_cnf_best(&bv_sat_cnf)) {
        (SatResult::Sat(m1), SatResult::Sat(m2)) => {
            assert!(bv_sat_cnf.eval(&m1));
            assert!(bv_sat_cnf.eval(&m2));
            let decoded1 = bv_map.decode_model(&m1);
            let decoded2 = bv_map.decode_model(&m2);
            assert!(bv_sat_constraints.iter().all(|c| c.eval(&decoded1)));
            assert!(bv_sat_constraints.iter().all(|c| c.eval(&decoded2)));
        }
        other => panic!("expected Sat parity on QF_BV, got {other:?}"),
    }

    // 4. QF_BV UNSAT instances: XOR involution and rotate roundtrip
    let bv_unsat_cases = vec![
        vec![BvConstraint::Ne(
            BvExpr::Xor(
                Box::new(BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone()))),
                Box::new(y.clone()),
            ),
            x.clone(),
        )],
        vec![BvConstraint::Ne(
            BvExpr::RotRConst(Box::new(BvExpr::RotLConst(Box::new(x.clone()), 3)), 3),
            x,
        )],
    ];
    for constraints in bv_unsat_cases {
        let (cnf, _) = bitblast(&constraints).expect("bitblast UNSAT QF_BV");
        match (solve_sat(&cnf), solve_cnf_best(&cnf)) {
            (SatResult::Unsat(p1), SatResult::Unsat(p2)) => {
                verify_lrat(&cnf, &p1).expect("pure-Rust QF_BV LRAT must verify");
                verify_lrat(&cnf, &p2).expect("best-backend QF_BV LRAT must verify");
            }
            other => panic!("expected Unsat parity on QF_BV, got {other:?}"),
        }
    }
}

#[test]
fn test_milp_integer_knapsack_and_parity() {
    // 0-1 Knapsack: maximize 60 x0 + 100 x1 + 120 x2 + 80 x3
    // s.t. 10 x0 + 20 x1 + 30 x2 + 15 x3 <= 50
    // Optimal: x0=1, x1=1, x2=0, x3=1 -> weight=45, value=240.
    let mut ks = MilpModel::new(MilpSense::Maximize);
    let x0 = ks.add_binary_var("x0", 60.0);
    let x1 = ks.add_binary_var("x1", 100.0);
    let x2 = ks.add_binary_var("x2", 120.0);
    let x3 = ks.add_binary_var("x3", 80.0);
    ks.add_le(vec![(x0, 10.0), (x1, 20.0), (x2, 30.0), (x3, 15.0)], 50.0);

    let sol_best = solve_milp(&ks).expect("solve_milp knapsack");
    let sol_fb = solve_milp_fallback(&ks).expect("solve_milp_fallback knapsack");

    assert_eq!(sol_best.status, MilpStatus::Optimal);
    assert_eq!(sol_fb.status, MilpStatus::Optimal);
    assert!((sol_best.objective_value - 240.0).abs() < 1e-6);
    assert!((sol_fb.objective_value - 240.0).abs() < 1e-6);
    assert_eq!(sol_best.rounded_int(x0), 1);
    assert_eq!(sol_best.rounded_int(x1), 1);
    assert_eq!(sol_best.rounded_int(x2), 0);
    assert_eq!(sol_best.rounded_int(x3), 1);

    // Bounded general integer MILP: maximize 3x + 5y s.t. 2x + 4y <= 13, x + y <= 5, x,y in 0..=5
    // Optimal: x=4, y=1 -> obj = 17.
    let mut ip = MilpModel::new(MilpSense::Maximize);
    let x = ip.add_integer_var("x", 0.0, 5.0, 3.0);
    let y = ip.add_integer_var("y", 0.0, 5.0, 5.0);
    ip.add_le(vec![(x, 2.0), (y, 4.0)], 13.0);
    ip.add_le(vec![(x, 1.0), (y, 1.0)], 5.0);

    let ip_best = solve_milp(&ip).expect("solve_milp integer program");
    let ip_fb = solve_milp_fallback(&ip).expect("solve_milp_fallback integer program");
    assert_eq!(ip_best.status, MilpStatus::Optimal);
    assert_eq!(ip_fb.status, MilpStatus::Optimal);
    assert!((ip_best.objective_value - 17.0).abs() < 1e-6);
    assert!((ip_fb.objective_value - 17.0).abs() < 1e-6);
}

#[test]
fn test_milp_infeasible_detection() {
    let mut model = MilpModel::new(MilpSense::Minimize);
    let x = model.add_binary_var("x", 1.0);
    let y = model.add_binary_var("y", 1.0);
    model.add_le(vec![(x, 1.0), (y, 1.0)], 0.0);
    model.add_ge(vec![(x, 1.0), (y, 1.0)], 1.0);

    let sol_best = solve_milp(&model).expect("solve_milp infeasible");
    let sol_fb = solve_milp_fallback(&model).expect("solve_milp_fallback infeasible");
    assert_eq!(sol_best.status, MilpStatus::Infeasible);
    assert_eq!(sol_fb.status, MilpStatus::Infeasible);
}

#[test]
fn test_milp_aes_4round_and_6round_active_sboxes() {
    // Always test the compact column-level Wide Trail MILP with both backends (works in --no-default-features too!).
    let col4 = build_aes_column_level_milp(4);
    let sol_col4 = solve_milp(&col4).expect("column-level AES 4-round MILP");
    assert_eq!(sol_col4.status, MilpStatus::Optimal);
    assert_eq!(
        sol_col4.objective_value.round() as usize,
        25,
        "AES 4-round column-level MILP must prove exact optimum = 25"
    );

    let col6 = build_aes_column_level_milp(6);
    let sol_col6 = solve_milp(&col6).expect("column-level AES 6-round MILP");
    assert_eq!(sol_col6.status, MilpStatus::Optimal);
    assert_eq!(
        sol_col6.objective_value.round() as usize,
        30,
        "AES 6-round column-level MILP must prove exact optimum = 30"
    );

    // When bundled HiGHS is enabled, solve the FULL 76-var (4-round) and 116-var (6-round)
    // byte-level MixColumns branch-number-5 MILPs directly!
    #[cfg(feature = "bundled-highs")]
    {
        let t0 = Instant::now();
        let aes4 = build_aes_byte_level_milp(4);
        let sol4 = solve_milp_highs(&aes4).expect("HiGHS AES 4-round byte-level MILP");
        let ms4 = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(sol4.status, MilpStatus::Optimal);
        assert_eq!(
            sol4.objective_value.round() as usize,
            25,
            "HiGHS AES 4-round byte-level MixColumns branch-5 MILP must prove exact optimum = 25"
        );
        eprintln!("HiGHS AES 4-round byte-level MILP (76 bin vars): opt=25 in {ms4:.2} ms");

        let t1 = Instant::now();
        let aes6 = build_aes_byte_level_milp(6);
        let sol6 = solve_milp_highs(&aes6).expect("HiGHS AES 6-round byte-level MILP");
        let ms6 = t1.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(sol6.status, MilpStatus::Optimal);
        assert_eq!(
            sol6.objective_value.round() as usize,
            30,
            "HiGHS AES 6-round byte-level MixColumns branch-5 MILP must prove exact optimum = 30"
        );
        eprintln!("HiGHS AES 6-round byte-level MILP (116 bin vars): opt=30 in {ms6:.2} ms");
    }
}

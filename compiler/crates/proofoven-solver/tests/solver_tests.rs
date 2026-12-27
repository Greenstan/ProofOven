use proofoven_solver::{
    BvConstraint, BvExpr, BvResult, CnfFormula, Lit, LratProof, SatResult, SolverConfig, bitblast,
    solve_bv, solve_sat, solve_sat_with_config, verify_lrat,
};

/// Build the Pigeonhole Principle CNF PHP(pigeons, holes):
/// `pigeons` pigeons must be placed into `holes` holes, at most one pigeon per hole.
/// Variable `p * holes + h + 1` means "pigeon `p` is in hole `h`".
fn pigeonhole_cnf(pigeons: usize, holes: usize) -> CnfFormula {
    let var = |p: usize, h: usize| -> Lit { (p * holes + h + 1) as Lit };
    let mut clauses = Vec::new();

    // Every pigeon must be in at least one hole.
    for p in 0..pigeons {
        let mut clause = Vec::with_capacity(holes);
        for h in 0..holes {
            clause.push(var(p, h));
        }
        clauses.push(clause);
    }

    // No two pigeons may occupy the same hole.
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

#[test]
fn test_sat_3sat_satisfiable() {
    // Non-trivial satisfiable 3-SAT formula over 6 variables.
    let formula = CnfFormula {
        num_vars: 6,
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
        ],
    };

    match solve_sat(&formula) {
        SatResult::Sat(model) => {
            assert_eq!(model.len(), 6);
            assert!(formula.eval(&model), "returned model must satisfy every clause");
        }
        other => panic!("expected Sat, got {other:?}"),
    }
}

#[test]
fn test_sat_empty_and_unit_contradictions() {
    // Direct empty clause.
    let f_empty = CnfFormula {
        num_vars: 1,
        clauses: vec![vec![1], vec![]],
    };
    match solve_sat(&f_empty) {
        SatResult::Unsat(proof) => {
            verify_lrat(&f_empty, &proof).expect("LRAT proof for empty clause must verify");
        }
        other => panic!("expected Unsat, got {other:?}"),
    }

    // Contradictory unit clauses.
    let f_unit = CnfFormula {
        num_vars: 1,
        clauses: vec![vec![1], vec![-1]],
    };
    match solve_sat(&f_unit) {
        SatResult::Unsat(proof) => {
            verify_lrat(&f_unit, &proof).expect("LRAT proof for unit conflict must verify");
        }
        other => panic!("expected Unsat, got {other:?}"),
    }

    // Chained level-0 propagation conflict.
    let f_chain = CnfFormula {
        num_vars: 4,
        clauses: vec![
            vec![1],
            vec![-1, 2],
            vec![-2, 3],
            vec![-3, 4],
            vec![-4],
        ],
    };
    match solve_sat(&f_chain) {
        SatResult::Unsat(proof) => {
            verify_lrat(&f_chain, &proof).expect("LRAT proof for level-0 chain must verify");
        }
        other => panic!("expected Unsat, got {other:?}"),
    }
}

#[test]
fn test_unsat_php_4_3_with_lrat() {
    let formula = pigeonhole_cnf(4, 3);
    match solve_sat(&formula) {
        SatResult::Unsat(proof) => {
            assert!(!proof.steps.is_empty());
            verify_lrat(&formula, &proof).expect("PHP(4,3) LRAT proof must verify");
            let text = proof.to_lrat_text();
            assert!(text.ends_with(" 0\n"), "LRAT text should end with ' 0\\n'");
            assert!(
                text.lines().last().unwrap().contains(" 0 "),
                "final LRAT line must encode empty clause"
            );
        }
        other => panic!("expected Unsat for PHP(4,3), got {other:?}"),
    }
}

#[test]
fn test_unsat_php_5_4_with_lrat() {
    let formula = pigeonhole_cnf(5, 4);
    match solve_sat(&formula) {
        SatResult::Unsat(proof) => {
            assert!(!proof.steps.is_empty());
            verify_lrat(&formula, &proof).expect("PHP(5,4) LRAT proof must verify");
        }
        other => panic!("expected Unsat for PHP(5,4), got {other:?}"),
    }
}

#[test]
fn test_corrupted_lrat_proofs_rejected() {
    let formula = pigeonhole_cnf(4, 3);
    let proof = match solve_sat(&formula) {
        SatResult::Unsat(p) => p,
        other => panic!("expected Unsat for PHP(4,3), got {other:?}"),
    };
    verify_lrat(&formula, &proof).expect("original proof must verify");

    // 1. Empty proof rejected.
    assert!(verify_lrat(&formula, &LratProof::default()).is_err());

    // 2. Truncated hints on last step rejected.
    let mut bad_hints = proof.clone();
    bad_hints.steps.last_mut().unwrap().hints.pop();
    assert!(verify_lrat(&formula, &bad_hints).is_err());

    // 3. Unknown hint ID rejected.
    let mut bad_id = proof.clone();
    bad_id.steps.last_mut().unwrap().hints.push(999_999);
    assert!(verify_lrat(&formula, &bad_id).is_err());

    // 4. Final step not deriving empty clause rejected.
    let mut no_empty = proof.clone();
    no_empty.steps.pop();
    assert!(verify_lrat(&formula, &no_empty).is_err());

    // 5. Mutated literal in a learned clause rejected.
    if proof.steps.len() >= 2 && !proof.steps[0].clause.is_empty() {
        let mut bad_clause = proof.clone();
        bad_clause.steps[0].clause[0] = -bad_clause.steps[0].clause[0];
        assert!(verify_lrat(&formula, &bad_clause).is_err());
    }
}

#[test]
fn test_solver_budget_limit() {
    let formula = pigeonhole_cnf(5, 4);
    let res = solve_sat_with_config(
        &formula,
        SolverConfig {
            max_conflicts: 1,
            max_decisions: 100_000,
        },
    );
    assert_eq!(res, SatResult::Unknown);
}

#[test]
fn test_qfbv_sat_add_and_xor() {
    // x + y == 42 && (x ^ y) == 20 on 8-bit x, y.
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let constraints = vec![
        BvConstraint::Eq(
            BvExpr::Add(Box::new(x.clone()), Box::new(y.clone())),
            BvExpr::Const(42, 8),
        ),
        BvConstraint::Eq(
            BvExpr::Xor(Box::new(x), Box::new(y)),
            BvExpr::Const(20, 8),
        ),
    ];

    match solve_bv(&constraints) {
        BvResult::Sat(model) => {
            let xv = model["x"];
            let yv = model["y"];
            assert!(xv < 256 && yv < 256);
            assert_eq!((xv + yv) & 0xff, 42);
            assert_eq!(xv ^ yv, 20);
            for c in &constraints {
                assert!(c.eval(&model));
            }
        }
        other => panic!("expected BvResult::Sat, got {other:?}"),
    }
}

#[test]
fn test_qfbv_sat_mixed_ops() {
    // Find 8-bit a, b such that:
    //   a < b, b <= 200, (b - a) == 17, (a << 1) == 0x24,
    //   Concat(Extract(a, 7, 4), Extract(b, 3, 0)) == 0x13
    let a = BvExpr::Var("a".to_string(), 8);
    let b = BvExpr::Var("b".to_string(), 8);
    let constraints = vec![
        BvConstraint::Ult(a.clone(), b.clone()),
        BvConstraint::Ule(b.clone(), BvExpr::Const(200, 8)),
        BvConstraint::Eq(
            BvExpr::Sub(Box::new(b.clone()), Box::new(a.clone())),
            BvExpr::Const(17, 8),
        ),
        BvConstraint::Eq(
            BvExpr::ShlConst(Box::new(a.clone()), 1),
            BvExpr::Const(0x24, 8),
        ),
        BvConstraint::Eq(
            BvExpr::Concat(
                Box::new(BvExpr::Extract {
                    expr: Box::new(a),
                    hi: 7,
                    lo: 4,
                }),
                Box::new(BvExpr::Extract {
                    expr: Box::new(b),
                    hi: 3,
                    lo: 0,
                }),
            ),
            BvExpr::Const(0x13, 8),
        ),
    ];

    match solve_bv(&constraints) {
        BvResult::Sat(model) => {
            for c in &constraints {
                assert!(c.eval(&model), "constraint failed on model {model:?}");
            }
        }
        other => panic!("expected BvResult::Sat, got {other:?}"),
    }
}

#[test]
fn test_qfbv_unsat_xor_involution_with_lrat() {
    // (x xor y) xor y != x (8-bit) -> UNSAT with verified LRAT proof.
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let lhs = BvExpr::Xor(
        Box::new(BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone()))),
        Box::new(y),
    );
    let constraints = vec![BvConstraint::Ne(lhs, x)];

    let (cnf, _) = bitblast(&constraints).expect("bitblast must succeed");
    match solve_bv(&constraints) {
        BvResult::Unsat(proof) => {
            verify_lrat(&cnf, &proof).expect("QF_BV xor involution LRAT proof must verify");
        }
        other => panic!("expected BvResult::Unsat, got {other:?}"),
    }
}

#[test]
fn test_qfbv_unsat_rotate_roundtrip_with_lrat() {
    // (x <<< 3) >>> 3 != x (8-bit) -> UNSAT with verified LRAT proof.
    let x = BvExpr::Var("x".to_string(), 8);
    let rot = BvExpr::RotRConst(Box::new(BvExpr::RotLConst(Box::new(x.clone()), 3)), 3);
    let constraints = vec![BvConstraint::Ne(rot, x)];

    let (cnf, _) = bitblast(&constraints).expect("bitblast must succeed");
    match solve_bv(&constraints) {
        BvResult::Unsat(proof) => {
            verify_lrat(&cnf, &proof).expect("QF_BV rotate roundtrip LRAT proof must verify");
        }
        other => panic!("expected BvResult::Unsat, got {other:?}"),
    }
}

#[test]
fn test_qfbv_unsat_arithmetic_and_bitwise_identities_with_lrat() {
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);

    // 1. (x + y) != (y + x)
    let add_comm = vec![BvConstraint::Ne(
        BvExpr::Add(Box::new(x.clone()), Box::new(y.clone())),
        BvExpr::Add(Box::new(y.clone()), Box::new(x.clone())),
    )];
    let (cnf1, _) = bitblast(&add_comm).unwrap();
    match solve_bv(&add_comm) {
        BvResult::Unsat(proof) => verify_lrat(&cnf1, &proof).unwrap(),
        other => panic!("expected Unsat for add commutativity, got {other:?}"),
    }

    // 2. (x - y) + y != x
    let sub_add = vec![BvConstraint::Ne(
        BvExpr::Add(
            Box::new(BvExpr::Sub(Box::new(x.clone()), Box::new(y.clone()))),
            Box::new(y.clone()),
        ),
        x.clone(),
    )];
    let (cnf2, _) = bitblast(&sub_add).unwrap();
    match solve_bv(&sub_add) {
        BvResult::Unsat(proof) => verify_lrat(&cnf2, &proof).unwrap(),
        other => panic!("expected Unsat for (x - y) + y == x, got {other:?}"),
    }

    // 3. De Morgan: !(x & y) != (!x | !y)
    let demorgan = vec![BvConstraint::Ne(
        BvExpr::Not(Box::new(BvExpr::And(
            Box::new(x.clone()),
            Box::new(y.clone()),
        ))),
        BvExpr::Or(
            Box::new(BvExpr::Not(Box::new(x.clone()))),
            Box::new(BvExpr::Not(Box::new(y))),
        ),
    )];
    let (cnf3, _) = bitblast(&demorgan).unwrap();
    match solve_bv(&demorgan) {
        BvResult::Unsat(proof) => verify_lrat(&cnf3, &proof).unwrap(),
        other => panic!("expected Unsat for De Morgan, got {other:?}"),
    }

    // 4. Ult irreflexivity: x < x
    let irrefl = vec![BvConstraint::Ult(x.clone(), x)];
    let (cnf4, _) = bitblast(&irrefl).unwrap();
    match solve_bv(&irrefl) {
        BvResult::Unsat(proof) => verify_lrat(&cnf4, &proof).unwrap(),
        other => panic!("expected Unsat for x < x, got {other:?}"),
    }
}

#[test]
fn test_lrat_json_roundtrip_and_boolean_bv_constraints() {
    let formula = pigeonhole_cnf(4, 3);
    let proof = match solve_sat(&formula) {
        SatResult::Unsat(p) => p,
        other => panic!("expected Unsat, got {other:?}"),
    };
    let json = proof.to_json().expect("serialize LRAT to JSON");
    let decoded = LratProof::from_json(&json).expect("deserialize LRAT from JSON");
    assert_eq!(proof, decoded);
    verify_lrat(&formula, &decoded).expect("roundtripped LRAT proof must verify");

    // Exercise BvConstraint::{And, Or, Not} and BvExpr::ShrConst.
    let x = BvExpr::Var("x".to_string(), 8);
    let constraints = vec![BvConstraint::And(vec![
        BvConstraint::Or(vec![
            BvConstraint::Eq(BvExpr::ShrConst(Box::new(x.clone()), 4), BvExpr::Const(0x0a, 8)),
            BvConstraint::Eq(BvExpr::ShrConst(Box::new(x.clone()), 4), BvExpr::Const(0x0b, 8)),
        ]),
        BvConstraint::Not(Box::new(BvConstraint::Eq(
            BvExpr::ShrConst(Box::new(x.clone()), 4),
            BvExpr::Const(0x0a, 8),
        ))),
        BvConstraint::Eq(
            BvExpr::And(Box::new(x), Box::new(BvExpr::Const(0x0f, 8))),
            BvExpr::Const(0x05, 8),
        ),
    ])];

    match solve_bv(&constraints) {
        BvResult::Sat(model) => {
            assert_eq!(model["x"], 0xb5);
            for c in &constraints {
                assert!(c.eval(&model));
            }
        }
        other => panic!("expected Sat, got {other:?}"),
    }
}

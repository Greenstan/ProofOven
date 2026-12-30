use proofoven_certcheck::{check_lrat, LratStep};

#[test]
fn lrat_scan_clause_handles_duplicate_literals_matching_solver_and_lean() {
    // DEEP-SLV-15: `[[1, 1], [-1]]` with empty-clause hint `[1, 2]` must be accepted.
    let cnf = vec![vec![1, 1], vec![-1]];
    let steps = vec![LratStep::Add {
        cid: 3,
        lits: vec![],
        hints: vec![1, 2],
    }];
    assert!(
        check_lrat(&cnf, &steps).is_ok(),
        "duplicate identical literal in hint clause [1, 1] must be accepted"
    );

    // Zero-FP: distinct open literals `[1, 2]` must still be rejected as OpenClause.
    let open_cnf = vec![vec![1, 2], vec![-1]];
    assert!(
        check_lrat(&open_cnf, &steps).is_err(),
        "distinct open literals [1, 2] must still be rejected"
    );

    // Duplicate literal in a non-empty derived clause `[1, 1]` resolved by `[-1]`.
    let dup_derived = vec![vec![1, 1], vec![-1]];
    let dup_steps = vec![
        LratStep::Add {
            cid: 3,
            lits: vec![1, 1],
            hints: vec![1],
        },
        LratStep::Add {
            cid: 4,
            lits: vec![],
            hints: vec![3, 2],
        },
    ];
    assert!(
        check_lrat(&dup_derived, &dup_steps).is_ok(),
        "duplicate literal propagation in derived clause must be accepted"
    );
}

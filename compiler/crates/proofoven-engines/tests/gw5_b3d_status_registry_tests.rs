//! Spec 17 Gate G-W5 Batch 3-D regression tests for fail-closed engine status
//! parsers (`status.rs`) and version pinning (`registry.rs`).

use proofoven_engines::registry::{EngineAvailability, EngineRegistry};
use proofoven_engines::status::{
    parse_cryptoverif_status, parse_proverif_status, parse_smtlib2_status, parse_tamarin_status,
    parse_tamarin_status_for_file, ObligationKind, ObligationStatus, OverallEngineStatus,
    WitnessKind,
};

// ---------------------------------------------------------------------------
// 1. Tamarin `--diff` `LHS :` / `RHS :` & `DiffLemma`
// ---------------------------------------------------------------------------

#[test]
fn tamarin_diff_spaced_lhs_rhs_and_difflemma_verified() {
    let out = r#"
/* All wellformedness checks were successful. */
summary of summaries:

analyzed: /tmp/dirA/model.spthy

  processing time: 0.12s

  LHS :
    exec_ok (exists-trace): verified (2 steps)
  RHS :
    exec_ok (exists-trace): verified (2 steps)
  DiffLemma:  Observational_equivalence : verified (19 steps)
"#;
    let expected = vec![
        ("exec_ok".to_string(), ObligationKind::SanityExistsTrace),
        (
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        ),
    ];
    let rep = parse_tamarin_status_for_file(
        out,
        "",
        Some(0),
        false,
        &expected,
        Some("/tmp/dirA/model.spthy"),
    );
    assert!(rep.unrecognized_lines.is_empty(), "{:?}", rep.unrecognized_lines);
    assert!(rep.duplicate_obligations.is_empty(), "{:?}", rep.duplicate_obligations);
    assert_eq!(rep.overall, OverallEngineStatus::Proved);
    assert!(matches!(
        rep.obligations.get("Observational_equivalence"),
        Some(ObligationStatus::Proved { .. })
    ));
}

#[test]
fn tamarin_diff_spaced_difflemma_and_all_traces_falsified() {
    let out_diff = r#"
/* All wellformedness checks were successful. */
summary of summaries:

analyzed: /tmp/dirA/diff.spthy

  LHS :
  RHS :
  DiffLemma :  Observational_equivalence : falsified - found trace (7 steps)
"#;
    let expected = vec![(
        "Observational_equivalence".to_string(),
        ObligationKind::Equivalence,
    )];
    let rep = parse_tamarin_status(out_diff, "", Some(0), false, &expected);
    match rep.overall {
        OverallEngineStatus::CandidateBurnt(ws) => {
            assert_eq!(ws.len(), 1);
            assert_eq!(ws[0].property, "Observational_equivalence");
            assert_eq!(ws[0].kind, WitnessKind::EquivalenceDivergence);
        }
        other => panic!("expected CandidateBurnt, got {other:?}"),
    }

    // `Observational_equivalence (all-traces): falsified - found trace`
    let out_all = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  RHS :
  Observational_equivalence (all-traces): falsified - found trace (5 steps)
"#;
    let rep_all = parse_tamarin_status(out_all, "", Some(0), false, &expected);
    match rep_all.overall {
        OverallEngineStatus::CandidateBurnt(ws) => {
            assert_eq!(ws.len(), 1);
            assert_eq!(ws[0].kind, WitnessKind::EquivalenceDivergence);
        }
        other => panic!("expected CandidateBurnt, got {other:?}"),
    }

    // `Observational_equivalence (diff): verified` and `(all-traces): verified`
    let out_diff_quant = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  Observational_equivalence (diff): verified (11 steps)
"#;
    assert_eq!(
        parse_tamarin_status(out_diff_quant, "", Some(0), false, &expected).overall,
        OverallEngineStatus::Proved
    );
    let out_all_ok = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  Observational_equivalence (all-traces): verified (11 steps)
"#;
    assert_eq!(
        parse_tamarin_status(out_all_ok, "", Some(0), false, &expected).overall,
        OverallEngineStatus::Proved
    );

    // Custom DiffLemma name with `(diff)` and falsified
    let out_custom = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  MyEquiv (diff): falsified - found trace (4 steps)
"#;
    let rep_custom = parse_tamarin_status(
        out_custom,
        "",
        Some(0),
        false,
        &[("MyEquiv".to_string(), ObligationKind::Equivalence)],
    );
    match rep_custom.overall {
        OverallEngineStatus::CandidateBurnt(ws) => {
            assert_eq!(ws.len(), 1);
            assert_eq!(ws[0].property, "MyEquiv");
            assert_eq!(ws[0].kind, WitnessKind::EquivalenceDivergence);
        }
        other => panic!("expected CandidateBurnt, got {other:?}"),
    }
}

#[test]
fn tamarin_diff_preserves_failure_across_lhs_and_rhs_and_blocks_exists_spoof() {
    let out_asym = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  LHS :
    exec_ok (exists-trace): falsified - no trace found (2 steps)
  RHS :
    exec_ok (exists-trace): verified (2 steps)
  DiffLemma:  Observational_equivalence : verified (10 steps)
"#;
    let expected = vec![
        ("exec_ok".to_string(), ObligationKind::SanityExistsTrace),
        (
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        ),
    ];
    let rep = parse_tamarin_status(out_asym, "", Some(0), false, &expected);
    assert!(matches!(rep.overall, OverallEngineStatus::ModelIllformed(_)));

    // Quantifier spoof via `DiffLemma: Observational_equivalence (exists-trace): verified`
    let spoof = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  DiffLemma:  Observational_equivalence (exists-trace): verified (1 steps)
"#;
    let rep_spoof = parse_tamarin_status(
        spoof,
        "",
        Some(0),
        false,
        &[(
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
    );
    assert!(matches!(
        rep_spoof.overall,
        OverallEngineStatus::ModelIllformed(_)
    ));

    // Duplicate `DiffLemma` even after side header must still fail closed
    let dup_diff = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  LHS :
  DiffLemma:  Observational_equivalence : verified (10 steps)
  RHS :
  DiffLemma:  Observational_equivalence : verified (10 steps)
"#;
    let rep_dup = parse_tamarin_status(
        dup_diff,
        "",
        Some(0),
        false,
        &[(
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
    );
    assert!(matches!(
        rep_dup.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Non-diff model cannot use `LHS :` / `RHS :` to disguise duplicate `sec_ok`
    let dup_nondiff = r#"
summary of summaries:
analyzed: /tmp/dirA/model.spthy
  LHS :
    sec_ok (all-traces): verified (1 steps)
  RHS :
    sec_ok (all-traces): verified (1 steps)
"#;
    let rep_nd = parse_tamarin_status(
        dup_nondiff,
        "",
        Some(0),
        false,
        &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
    );
    assert!(matches!(
        rep_nd.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Diff mode requires non-diff lemmas on BOTH LHS and RHS (missing RHS fails closed)
    let missing_rhs = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  LHS :
    sec_x (all-traces): verified (3 steps)
  RHS :
  DiffLemma:  Observational_equivalence : verified (10 steps)
"#;
    let diff_expected = vec![
        ("sec_x".to_string(), ObligationKind::SecurityAllTraces),
        (
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        ),
    ];
    let rep_mrhs = parse_tamarin_status(missing_rhs, "", Some(0), false, &diff_expected);
    assert!(
        rep_mrhs
            .missing_obligations
            .contains(&"sec_x (missing RHS)".to_string()),
        "expected `sec_x (missing RHS)` in {:?}",
        rep_mrhs.missing_obligations
    );
    assert_ne!(rep_mrhs.overall, OverallEngineStatus::Proved);
    assert!(matches!(
        rep_mrhs.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Missing LHS also fails closed
    let missing_lhs = r#"
summary of summaries:
analyzed: /tmp/dirA/diff.spthy
  LHS :
  RHS :
    sec_x (all-traces): verified (3 steps)
  DiffLemma:  Observational_equivalence : verified (10 steps)
"#;
    let rep_mlhs = parse_tamarin_status(missing_lhs, "", Some(0), false, &diff_expected);
    assert!(
        rep_mlhs
            .missing_obligations
            .contains(&"sec_x (missing LHS)".to_string()),
        "expected `sec_x (missing LHS)` in {:?}",
        rep_mlhs.missing_obligations
    );
    assert_ne!(rep_mlhs.overall, OverallEngineStatus::Proved);
}

// ---------------------------------------------------------------------------
// 2. Tamarin `analyzed:` path binding
// ---------------------------------------------------------------------------

#[test]
fn tamarin_analyzed_path_binding_accepts_match_and_rejects_mismatches() {
    let expected = vec![("sec_ok".to_string(), ObligationKind::SecurityAllTraces)];
    let mk_out = |path_line: &str| {
        format!(
            "/* All wellformedness checks were successful. */\nsummary of summaries:\n{path_line}\n  sec_ok (all-traces): verified (2 steps)\n"
        )
    };

    // Exact absolute path match -> Proved
    let ok = parse_tamarin_status_for_file(
        &mk_out("analyzed: /tmp/dirB/model.spthy"),
        "",
        Some(0),
        false,
        &expected,
        Some("/tmp/dirB/model.spthy"),
    );
    assert_eq!(ok.overall, OverallEngineStatus::Proved);

    // Bare expected filename matches absolute analyzed path with same basename
    let ok_bare = parse_tamarin_status_for_file(
        &mk_out("analyzed: /tmp/dirB/model.spthy"),
        "",
        Some(0),
        false,
        &expected,
        Some("model.spthy"),
    );
    assert_eq!(ok_bare.overall, OverallEngineStatus::Proved);

    // Relative directory suffix match
    let ok_suffix = parse_tamarin_status_for_file(
        &mk_out("analyzed: /tmp/dirB/model.spthy"),
        "",
        Some(0),
        false,
        &expected,
        Some("dirB/model.spthy"),
    );
    assert_eq!(ok_suffix.overall, OverallEngineStatus::Proved);

    // Different filename in different directory -> mismatch
    let bad_file = parse_tamarin_status_for_file(
        &mk_out("analyzed: /tmp/dirA/other.spthy"),
        "",
        Some(0),
        false,
        &expected,
        Some("/tmp/dirB/model.spthy"),
    );
    assert_eq!(
        bad_file.overall,
        OverallEngineStatus::UnknownInconclusive("Tamarin analyzed path mismatch".to_string())
    );

    // Same filename in DIFFERENT absolute directory -> mismatch
    let bad_dir = parse_tamarin_status_for_file(
        &mk_out("analyzed: /tmp/dirA/model.spthy"),
        "",
        Some(0),
        false,
        &expected,
        Some("/tmp/dirB/model.spthy"),
    );
    assert_eq!(
        bad_dir.overall,
        OverallEngineStatus::UnknownInconclusive("Tamarin analyzed path mismatch".to_string())
    );

    // Missing `analyzed:` line -> mismatch
    let missing = parse_tamarin_status_for_file(
        &mk_out(""),
        "",
        Some(0),
        false,
        &expected,
        Some("/tmp/dirB/model.spthy"),
    );
    assert_eq!(
        missing.overall,
        OverallEngineStatus::UnknownInconclusive("Tamarin analyzed path mismatch".to_string())
    );

    // Concatenated second mismatched `analyzed:` line -> mismatch
    let mixed = parse_tamarin_status_for_file(
        &mk_out("analyzed: /tmp/dirB/model.spthy\nanalyzed: /tmp/dirA/other.spthy"),
        "",
        Some(0),
        false,
        &expected,
        Some("/tmp/dirB/model.spthy"),
    );
    assert_eq!(
        mixed.overall,
        OverallEngineStatus::UnknownInconclusive("Tamarin analyzed path mismatch".to_string())
    );

    // Backwards-compatible wrapper ignores `analyzed:` when `expected_file` is None
    assert_eq!(
        parse_tamarin_status(&mk_out(""), "", Some(0), false, &expected).overall,
        OverallEngineStatus::Proved
    );
}

// ---------------------------------------------------------------------------
// 3. ProVerif strict query matching
// ---------------------------------------------------------------------------

#[test]
fn proverif_strict_query_matching_rejects_wrong_rhs_arity_modality_and_attacker() {
    let agree_expected = vec![(
        "inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a,t))".to_string(),
        ObligationKind::SecurityAllTraces,
    )];

    // Valid alpha-renamed match succeeds
    let agree_ok = "Verification summary:\nQuery inj-event(Commit_A(a_1, b_1, t_1)) ==> inj-event(Running_B(b_1, a_1, t_1)) is true.\n";
    assert_eq!(
        parse_proverif_status(agree_ok, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::Proved
    );

    // Wrong RHS event name -> rejected
    let wrong_rhs = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> inj-event(Wrong_B(b,a,t)) is true.\n";
    assert!(matches!(
        parse_proverif_status(wrong_rhs, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Wrong LHS arity -> rejected
    let wrong_lhs_arity = "Verification summary:\nQuery inj-event(Commit_A(a,b)) ==> inj-event(Running_B(b,a,t)) is true.\n";
    assert!(matches!(
        parse_proverif_status(wrong_lhs_arity, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Wrong RHS arity -> rejected
    let wrong_rhs_arity = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a)) is true.\n";
    assert!(matches!(
        parse_proverif_status(wrong_rhs_arity, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Non-injective `event(...)` MUST NEVER match `inj-event(...)`
    let non_inj_both = "Verification summary:\nQuery event(Commit_A(a,b,t)) ==> event(Running_B(b,a,t)) is true.\n";
    assert!(matches!(
        parse_proverif_status(non_inj_both, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let non_inj_rhs = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> event(Running_B(b,a,t)) is true.\n";
    assert!(matches!(
        parse_proverif_status(non_inj_rhs, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let non_inj_lhs = "Verification summary:\nQuery event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a,t)) is true.\n";
    assert!(matches!(
        parse_proverif_status(non_inj_lhs, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Extra compromise escape disjunct on RHS -> rejected
    let extra_rhs = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a,t)) || event(RevLtk(a)) is true.\n";
    assert!(matches!(
        parse_proverif_status(extra_rhs, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Secrecy queries: exact event name, arity, attacker presence, operator, and bound arg slot
    let sec_expected = vec![(
        "event(Secret_k(a,b,s)) && attacker(s)".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let sec_ok = "Verification summary:\nQuery not (event(Secret_k(x, y, z)) && attacker(z)) is true.\n";
    assert_eq!(
        parse_proverif_status(sec_ok, "", Some(0), false, &sec_expected, false).overall,
        OverallEngineStatus::Proved
    );
    let sec_wrong_arity = "Verification summary:\nQuery event(Secret_k(a,b)) && attacker(s) is true.\n";
    assert!(matches!(
        parse_proverif_status(sec_wrong_arity, "", Some(0), false, &sec_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let sec_no_attacker = "Verification summary:\nQuery event(Secret_k(a,b,s)) is true.\n";
    assert!(matches!(
        parse_proverif_status(sec_no_attacker, "", Some(0), false, &sec_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let sec_wrong_arg = "Verification summary:\nQuery event(Secret_k(x, y, z)) && attacker(x) is true.\n";
    assert!(matches!(
        parse_proverif_status(sec_wrong_arg, "", Some(0), false, &sec_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let sec_wrong_op = "Verification summary:\nQuery event(Secret_k(a,b,s)) || attacker(s) is true.\n";
    assert!(matches!(
        parse_proverif_status(sec_wrong_op, "", Some(0), false, &sec_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Inner `not attacker(s)` must NOT match positive `attacker(s)`
    let sec_inner_not = "Verification summary:\nQuery event(Secret_k(a,b,s)) && not attacker(s) is true.\n";
    assert!(matches!(
        parse_proverif_status(sec_inner_not, "", Some(0), false, &sec_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Swapped variable order must NOT match (`Running_B(a,b,t)` vs `Running_B(b,a,t)`)
    let swapped_vars = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(a,b,t)) is true.\n";
    assert!(matches!(
        parse_proverif_status(swapped_vars, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Unbound variable must NOT match (`Running_B(b,a,t2)` vs `Running_B(b,a,t)`)
    let unbound_var = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a,t2)) is true.\n";
    assert!(matches!(
        parse_proverif_status(unbound_var, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Unrelated compromise disjunct vars (`RevLtk(x) || RevLtk(y)` vs `RevLtk(a) || RevLtk(b)`)
    let rev_expected = vec![(
        "event(Commit(a,b,t)) ==> event(RevLtk(a)) || event(RevLtk(b))".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let rev_ok = "Verification summary:\nQuery event(Commit(p,q,r)) ==> event(RevLtk(p)) || event(RevLtk(q)) is true.\n";
    assert_eq!(
        parse_proverif_status(rev_ok, "", Some(0), false, &rev_expected, false).overall,
        OverallEngineStatus::Proved
    );
    let rev_unrelated = "Verification summary:\nQuery event(Commit(a,b,t)) ==> event(RevLtk(x)) || event(RevLtk(y)) is true.\n";
    assert!(matches!(
        parse_proverif_status(rev_unrelated, "", Some(0), false, &rev_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Grouping / precedence preservation: `(A || B) && C` must NOT match `A || (B && C)`
    let prec_expected = vec![(
        "event(A(x)) || (event(B(x)) && attacker(x))".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let prec_wrong = "Verification summary:\nQuery (event(A(x)) || event(B(x))) && attacker(x) is true.\n";
    assert!(matches!(
        parse_proverif_status(prec_wrong, "", Some(0), false, &prec_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let prec_ok = "Verification summary:\nQuery not (event(A(z)) || (event(B(z)) && attacker(z))) is true.\n";
    assert_eq!(
        parse_proverif_status(prec_ok, "", Some(0), false, &prec_expected, false).overall,
        OverallEngineStatus::Proved
    );

    // Bare `attacker(k1)` must NOT match `attacker(k2)` (no alpha-renaming without Event/Implies)
    let bare_expected = vec![(
        "attacker(k1)".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let bare_wrong = "Verification summary:\nQuery not attacker(k2[]) is true.\n";
    assert!(matches!(
        parse_proverif_status(bare_wrong, "", Some(0), false, &bare_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // `not` keyword boundary: `not event(RoleComplete_Alice(x,y))` matches,
    // `notify(x)` is never treated as `not ify(x)`
    let role_expected = vec![(
        "event(RoleComplete_Alice(x,y))".to_string(),
        ObligationKind::ReachabilityQuery,
    )];
    let role_ok = "Verification summary:\nQuery not event(RoleComplete_Alice(x_1, y_1)) is false.\n";
    assert_eq!(
        parse_proverif_status(role_ok, "", Some(0), false, &role_expected, false).overall,
        OverallEngineStatus::Proved
    );
    let notify_not_kw = "Verification summary:\nQuery notify(event(RoleComplete_Alice(x_1, y_1))) is false.\n";
    assert!(matches!(
        parse_proverif_status(notify_not_kw, "", Some(0), false, &role_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Trailing junk, unbalanced parens, and multiple `==>` fail closed
    let multi_imp = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a,t)) ==> inj-event(Commit_A(a,b,t)) is true.\n";
    assert!(matches!(
        parse_proverif_status(multi_imp, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let trailing_junk = "Verification summary:\nQuery inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a,t)) junk is true.\n";
    assert!(matches!(
        parse_proverif_status(trailing_junk, "", Some(0), false, &agree_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let unbal = "Verification summary:\nQuery (event(Secret_k(a,b,s)) && attacker(s) is true.\n";
    assert!(matches!(
        parse_proverif_status(unbal, "", Some(0), false, &sec_expected, false).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // `remaining_expected` preference: two alpha-equivalent expected entries match 1-to-1,
    // while a genuine duplicate output for a single expected entry is still rejected.
    let two_alpha_expected = vec![
        (
            "inj-event(Commit_A(a,b,t)) ==> inj-event(Running_B(b,a,t))".to_string(),
            ObligationKind::SecurityAllTraces,
        ),
        (
            "inj-event(Commit_A(x,y,z)) ==> inj-event(Running_B(y,x,z))".to_string(),
            ObligationKind::SecurityAllTraces,
        ),
    ];
    let two_alpha_out = "Verification summary:\n\
Query inj-event(Commit_A(a_1, b_1, t_1)) ==> inj-event(Running_B(b_1, a_1, t_1)) is true.\n\
Query inj-event(Commit_A(p_1, q_1, r_1)) ==> inj-event(Running_B(q_1, p_1, r_1)) is true.\n";
    let two_rep = parse_proverif_status(two_alpha_out, "", Some(0), false, &two_alpha_expected, false);
    assert!(two_rep.duplicate_obligations.is_empty(), "{:?}", two_rep.duplicate_obligations);
    assert!(two_rep.missing_obligations.is_empty(), "{:?}", two_rep.missing_obligations);
    assert_eq!(two_rep.overall, OverallEngineStatus::Proved);

    let dup_single_out = "Verification summary:\n\
Query inj-event(Commit_A(a_1, b_1, t_1)) ==> inj-event(Running_B(b_1, a_1, t_1)) is true.\n\
Query inj-event(Commit_A(p_1, q_1, r_1)) ==> inj-event(Running_B(q_1, p_1, r_1)) is true.\n";
    let dup_rep = parse_proverif_status(dup_single_out, "", Some(0), false, &agree_expected, false);
    assert_eq!(dup_rep.duplicate_obligations.len(), 1);
    assert!(matches!(
        dup_rep.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // M5 (Const `[]` preservation under alpha-renaming):
    let const_att_exp = vec![(
        "event(A(x)) ==> attacker(k1[])".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let const_att_bad = "Verification summary:\nQuery event(A(x_1)) ==> attacker(k2[]) is true.\n";
    assert_ne!(
        parse_proverif_status(const_att_bad, "", Some(0), false, &const_att_exp, false).overall,
        OverallEngineStatus::Proved,
        "k2[] must not alpha-match k1[]"
    );
    let const_att_ok = "Verification summary:\nQuery event(A(x_1)) ==> attacker(k1[]) is true.\n";
    assert_eq!(
        parse_proverif_status(const_att_ok, "", Some(0), false, &const_att_exp, false).overall,
        OverallEngineStatus::Proved
    );

    let const_eq_exp = vec![(
        "event(A(x)) ==> x = k1[]".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let const_eq_bad = "Verification summary:\nQuery event(A(x_1)) ==> x_1 = k2[] is true.\n";
    assert_ne!(
        parse_proverif_status(const_eq_bad, "", Some(0), false, &const_eq_exp, false).overall,
        OverallEngineStatus::Proved,
        "x_1 = k2[] must not alpha-match x = k1[]"
    );

    let const_ev_exp = vec![(
        "event(A(k1[]))".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let const_ev_bad = "Verification summary:\nQuery event(A(k2[])) is true.\n";
    assert_ne!(
        parse_proverif_status(const_ev_bad, "", Some(0), false, &const_ev_exp, false).overall,
        OverallEngineStatus::Proved,
        "event(A(k2[])) must not alpha-match event(A(k1[]))"
    );

    let bare_k1_exp = vec![(
        "attacker(k1)".to_string(),
        ObligationKind::SecurityAllTraces,
    )];
    let bare_k1_ok = "Verification summary:\nQuery not attacker(k1[]) is true.\n";
    assert_eq!(
        parse_proverif_status(bare_k1_ok, "", Some(0), false, &bare_k1_exp, false).overall,
        OverallEngineStatus::Proved
    );
    let bare_k2_bad = "Verification summary:\nQuery not attacker(k2[]) is true.\n";
    assert_ne!(
        parse_proverif_status(bare_k2_bad, "", Some(0), false, &bare_k1_exp, false).overall,
        OverallEngineStatus::Proved
    );
}

// ---------------------------------------------------------------------------
// 4. ProVerif summary terminator & trailing `cannot be proved.`
// ---------------------------------------------------------------------------

#[test]
fn proverif_summary_scans_past_dashes_and_catches_trailing_cannot_be_proved() {
    let out = r#"
--------------------------------------------------------------
Verification summary:

Query not attacker(s_ok[]) is true.

--------------------------------------------------------------
Query not attacker(s_tail[]) cannot be proved.

--------------------------------------------------------------
"#;
    let expected = vec![
        (
            "attacker(s_ok)".to_string(),
            ObligationKind::SecurityAllTraces,
        ),
        (
            "attacker(s_tail)".to_string(),
            ObligationKind::SecurityAllTraces,
        ),
    ];
    let rep = parse_proverif_status(out, "", Some(0), false, &expected, false);
    assert!(
        matches!(rep.overall, OverallEngineStatus::UnknownNoProof(_)),
        "expected UnknownNoProof for trailing cannot be proved, got {:?}",
        rep.overall
    );
    assert!(matches!(
        rep.obligations.get("attacker(s_tail)"),
        Some(ObligationStatus::UnknownNoProof { .. })
    ));

    // Also catch trailing `is false.` after `----` even when not in expected list
    let out_false = r#"
Verification summary:
Query not attacker(s_ok[]) is true.
--------------------------------------------------------------
Query not attacker(s_leak[]) is false.
--------------------------------------------------------------
"#;
    let rep_f = parse_proverif_status(
        out_false,
        "",
        Some(0),
        false,
        &[(
            "attacker(s_ok)".to_string(),
            ObligationKind::SecurityAllTraces,
        )],
        false,
    );
    assert!(matches!(
        rep_f.overall,
        OverallEngineStatus::CandidateBurnt(_)
    ));
}

// ---------------------------------------------------------------------------
// 5. ProVerif `Termination warning:` on non-equiv vs equiv
// ---------------------------------------------------------------------------

#[test]
fn proverif_termination_warning_downgrades_non_equiv_but_allows_pure_equiv() {
    let non_equiv_out = r#"
Termination warning: v_1 = exp(g, x) might cause non-termination.
Verification summary:
Query not attacker(s_ok[]) is true.
"#;
    let rep = parse_proverif_status(
        non_equiv_out,
        "",
        Some(0),
        false,
        &[(
            "attacker(s_ok)".to_string(),
            ObligationKind::SecurityAllTraces,
        )],
        false,
    );
    assert!(
        rep.warnings
            .iter()
            .any(|w| w.contains("Termination warning:")),
        "expected Termination warning recorded in warnings: {:?}",
        rep.warnings
    );
    assert_eq!(
        rep.overall,
        OverallEngineStatus::UnknownInconclusive(
            "ProVerif emitted Termination warning on non-equivalence proof".to_string()
        )
    );

    let equiv_out = r#"
Termination warning: v_1 = exp(g, x) might cause non-termination.
Verification summary:
Observational equivalence is true.
"#;
    let rep_eq = parse_proverif_status(
        equiv_out,
        "",
        Some(0),
        false,
        &[(
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
        false,
    );
    assert!(rep_eq.warnings.is_empty());
    assert_eq!(rep_eq.advisories.len(), 1);
    assert_eq!(rep_eq.overall, OverallEngineStatus::Proved);
}

// ---------------------------------------------------------------------------
// 6. SMT-LIB 2.6 & CryptoVerif status parsers
// ---------------------------------------------------------------------------

#[test]
fn smtlib2_rejects_trailing_contradictions_and_stderr_warnings() {
    // smt_unsat_then_sat
    assert!(matches!(
        parse_smtlib2_status("unsat\nsat\n", "", Some(0), false, true).overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_smtlib2_status("unsat\nunknown\n", "", Some(0), false, true).overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_smtlib2_status("unsat\nunsupported\n", "", Some(0), false, true).overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_smtlib2_status("unsat\n(error \"late failure\")\n", "", Some(0), false, true).overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_smtlib2_status("unsat\nextra_token\n", "", Some(0), false, true).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    // smt_unsat_stderr_warning
    assert!(matches!(
        parse_smtlib2_status("unsat\n", "WARNING: incomplete logic\n", Some(0), false, true)
            .overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_smtlib2_status("unsat\n", "solver diagnostic error\n", Some(0), false, true).overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    // Clean sat with model remains CandidateBurnt; sat followed by unsat fails closed
    assert!(matches!(
        parse_smtlib2_status("sat\n(model)\n", "", Some(0), false, true).overall,
        OverallEngineStatus::CandidateBurnt(_)
    ));
    assert!(matches!(
        parse_smtlib2_status("sat\n(model)\nunsat\n", "", Some(0), false, true).overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
}

#[test]
fn cryptoverif_rejects_warnings_stderr_and_contradictory_results() {
    let expected = vec!["secrecy of k".to_string()];

    // Warning in stderr or stdout -> ModelIllformed
    assert!(matches!(
        parse_cryptoverif_status(
            "RESULT Proved secrecy of k\n",
            "Warning: unverified assumption\n",
            Some(0),
            false,
            &expected
        )
        .overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_cryptoverif_status(
            "Warning: potential issue\nRESULT Proved secrecy of k\n",
            "",
            Some(0),
            false,
            &expected
        )
        .overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_cryptoverif_status(
            "RESULT Proved secrecy of k\n",
            "unexpected stderr diagnostic\n",
            Some(0),
            false,
            &expected
        )
        .overall,
        OverallEngineStatus::ModelIllformed(_)
    ));

    // Same obligation Proved then Could not prove -> never Proved (ModelIllformed)
    let contra_same = "RESULT Proved secrecy of k\nRESULT Could not prove secrecy of k\n";
    let rep_same = parse_cryptoverif_status(contra_same, "", Some(0), false, &expected);
    assert!(
        matches!(rep_same.overall, OverallEngineStatus::ModelIllformed(_)),
        "got {:?}",
        rep_same.overall
    );
    assert!(matches!(
        rep_same.obligations.get("secrecy of k"),
        Some(ObligationStatus::UnknownNoProof { .. })
    ));

    // Expected obligation Proved, another obligation Could not prove -> never Proved
    let contra_other =
        "RESULT Proved secrecy of k\nRESULT Could not prove authenticity of m\n";
    let rep_other = parse_cryptoverif_status(contra_other, "", Some(0), false, &expected);
    assert!(matches!(
        rep_other.overall,
        OverallEngineStatus::UnknownNoProof(_)
    ));

    // Unrecognized RESULT line -> UnknownInconclusive (never Proved)
    let weird = "RESULT Proved secrecy of k\nRESULT Unknown query foo\n";
    assert!(matches!(
        parse_cryptoverif_status(weird, "", Some(0), false, &expected).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // Empty expected_obligations with `RESULT Proved ...` -> UnknownInconclusive (never Proved)
    let empty_rep = parse_cryptoverif_status(
        "RESULT Proved secrecy of k\nAll queries proved.\n",
        "",
        Some(0),
        false,
        &[],
    );
    assert_eq!(
        empty_rep.overall,
        OverallEngineStatus::UnknownInconclusive(
            "no expected CryptoVerif obligations".to_string()
        )
    );
}

// ---------------------------------------------------------------------------
// 7. Fail-closed version pins in `registry.rs`
// ---------------------------------------------------------------------------

#[cfg(unix)]
#[test]
fn registry_rejects_unparseable_and_empty_version_banners_fail_closed() {
    use std::os::unix::fs::PermissionsExt;

    let reg = EngineRegistry::new();
    let cases = [
        (
            "tam_unknown",
            "tamarin",
            "tamarin-prover",
            "#!/bin/sh\necho 'tamarin-prover unknown'\n",
            ">= 1.12.0",
        ),
        (
            "tam_empty",
            "tamarin",
            "tamarin-prover",
            "#!/bin/sh\nexit 0\n",
            ">= 1.12.0",
        ),
        (
            "pv_nightly",
            "proverif",
            "proverif",
            "#!/bin/sh\necho 'proverif nightly'\n",
            ">= 2.05",
        ),
        (
            "pv_empty",
            "proverif",
            "proverif",
            "#!/bin/sh\nexit 0\n",
            ">= 2.05",
        ),
    ];

    for (tag, id, bin_name, script, req) in cases {
        let dir = std::env::temp_dir().join(format!(
            "proofoven_gw5_b3d_{tag}_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join(bin_name);
        std::fs::write(&bin, script).unwrap();
        let mut perms = std::fs::metadata(&bin).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&bin, perms).unwrap();

        let avail = reg.probe_tool_in_dirs(id, &[dir.clone()]);
        let _ = std::fs::remove_dir_all(&dir);

        assert!(
            matches!(
                avail,
                EngineAvailability::VersionMismatch {
                    ref required_version,
                    ..
                } if required_version == req
            ),
            "case `{tag}` expected VersionMismatch({req}), got {avail:?}"
        );
    }

    // Valid pinned versions must still report Available
    let ok_cases = [
        (
            "tam_ok",
            "tamarin",
            "tamarin-prover",
            "#!/bin/sh\necho 'tamarin-prover 1.12.0, (C) test'\n",
        ),
        (
            "pv_ok",
            "proverif",
            "proverif",
            "#!/bin/sh\necho 'Proverif 2.05. Cryptographic protocol verifier'\n",
        ),
    ];
    for (tag, id, bin_name, script) in ok_cases {
        let dir = std::env::temp_dir().join(format!(
            "proofoven_gw5_b3d_{tag}_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join(bin_name);
        std::fs::write(&bin, script).unwrap();
        let mut perms = std::fs::metadata(&bin).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&bin, perms).unwrap();

        let avail = reg.probe_tool_in_dirs(id, &[dir.clone()]);
        let _ = std::fs::remove_dir_all(&dir);

        assert!(
            matches!(avail, EngineAvailability::Available { .. }),
            "case `{tag}` expected Available, got {avail:?}"
        );
    }
}

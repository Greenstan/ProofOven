#![cfg(test)]

use super::*;

#[test]
fn tamarin_verbatim_clean_verified_and_falsified_and_diff() {
    let out = r#"
/* All wellformedness checks were successful. */
lemma sec_leak:
  all-traces "All s #i. Secret(s)@i ==> not (Ex #j. K(s)@j)"
solve( !KU( ~s ) @ #vk )
  case Send
  SOLVED // trace found
qed

==============================================================================
summary of summaries:

analyzed: /tmp/test.spthy

  processing time: 0.42s

  LHS :
    exec_ok (exists-trace): verified (2 steps)
    sec_ok (all-traces): verified (2 steps)
    sec_leak (all-traces): falsified - found trace (3 steps)
  RHS :
    exec_ok (exists-trace): verified (2 steps)
    sec_ok (all-traces): verified (2 steps)
    sec_leak (all-traces): verified (2 steps)
  DiffLemma:  Observational_equivalence : verified (36 steps)

==============================================================================
"#;
    let expected = vec![
        ("exec_ok".to_string(), ObligationKind::SanityExistsTrace),
        ("sec_ok".to_string(), ObligationKind::SecurityAllTraces),
        ("sec_leak".to_string(), ObligationKind::SecurityAllTraces),
        (
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        ),
    ];
    let rep = parse_tamarin_status(out, "", Some(0), false, &expected);
    assert!(rep.warnings.is_empty(), "clean wellformedness must NOT warn");
    assert!(matches!(rep.overall, OverallEngineStatus::CandidateBurnt(_)));
    assert!(matches!(
        rep.obligations.get("exec_ok"),
        Some(ObligationStatus::SanityPass { .. })
    ));
    assert!(matches!(
        rep.obligations.get("sec_ok"),
        Some(ObligationStatus::Proved { .. })
    ));
    assert!(matches!(
        rep.obligations.get("Observational_equivalence"),
        Some(ObligationStatus::Proved { .. })
    ));
    if let OverallEngineStatus::CandidateBurnt(ws) = rep.overall {
        assert_eq!(ws.len(), 1);
        assert_eq!(ws[0].property, "sec_leak");
        assert_eq!(ws[0].attacker_term.as_deref(), Some("~s"));
    }
}

#[test]
fn tamarin_verbatim_vacuity_warning_parse_error_and_incomplete() {
    // Vacuity
    let vac = "\
/* All wellformedness checks were successful. */
summary of summaries:
  vac_fail (exists-trace): falsified - no trace found (2 steps)
";
    let rep = parse_tamarin_status(
        vac,
        "",
        Some(0),
        false,
        &[("vac_fail".to_string(), ObligationKind::SanityExistsTrace)],
    );
    assert!(matches!(rep.overall, OverallEngineStatus::ModelIllformed(_)));

    // Wellformedness warning
    let warn = "WARNING: the following wellformedness checks failed!\nquit-on-warning mode selected - aborting on wellformedness errors.\n";
    let rep_w = parse_tamarin_status("", warn, Some(1), false, &[]);
    assert!(matches!(rep_w.overall, OverallEngineStatus::ModelIllformed(_)));

    // Parse error (verbatim 1.12.0, no "parse error" substring!)
    let parse_err = "\"t_parse.spthy\" (line 5, column 1):\nunexpected end of input\nfacts must start with upper-case letters\n";
    let rep_p = parse_tamarin_status("", parse_err, Some(1), false, &[]);
    assert!(matches!(rep_p.overall, OverallEngineStatus::ModelIllformed(_)));

    // Diff falsified
    let diff_fail = "\
/* All wellformedness checks were successful. */
summary of summaries:
  DiffLemma:  Observational_equivalence : falsified - found trace (7 steps)
";
    let rep_d = parse_tamarin_status(
        diff_fail,
        "",
        Some(0),
        false,
        &[(
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
    );
    assert!(matches!(rep_d.overall, OverallEngineStatus::CandidateBurnt(_)));

    // Incomplete
    let inc = "\
summary of summaries:
  sec_ok (all-traces): analysis incomplete (120 steps)
";
    let rep_i = parse_tamarin_status(
        inc,
        "",
        Some(0),
        false,
        &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
    );
    assert!(matches!(
        rep_i.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
}

#[test]
fn tamarin_missing_or_duplicate_obligations_fail_closed() {
    let out = "summary of summaries:\n  sec_ok (all-traces): verified (2 steps)\n";
    let rep = parse_tamarin_status(
        out,
        "",
        Some(0),
        false,
        &[
            ("sec_ok".to_string(), ObligationKind::SecurityAllTraces),
            ("missing_one".to_string(), ObligationKind::SecurityAllTraces),
        ],
    );
    assert!(matches!(
        rep.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    assert_eq!(rep.missing_obligations, vec!["missing_one"]);

    let dup = "summary of summaries:\n  sec_ok (all-traces): verified (2 steps)\n  sec_ok (all-traces): verified (2 steps)\n";
    let rep_dup = parse_tamarin_status(
        dup,
        "",
        Some(0),
        false,
        &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
    );
    assert!(matches!(
        rep_dup.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
}

#[test]
fn proverif_verbatim_summary_and_advisory_termination_warning() {
    let out = r#"
Termination warning: v_1 = exp(g, x) might cause non-termination.
--------------------------------------------------------------
Verification summary:

Query not attacker(s_ok[]) is true.

Query not event(Done) is false.

Observational equivalence is true.

--------------------------------------------------------------
"#;
    let expected = vec![
        (
            "attacker(s_ok)".to_string(),
            ObligationKind::SecurityAllTraces,
        ),
        ("event(Done)".to_string(), ObligationKind::ReachabilityQuery),
        (
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        ),
    ];
    let rep = parse_proverif_status(out, "", Some(0), false, &expected, false);
    assert_eq!(rep.warnings.len(), 1, "Termination warning must warn on non-equiv proof");
    assert_eq!(
        rep.overall,
        OverallEngineStatus::UnknownInconclusive(
            "ProVerif emitted Termination warning on non-equivalence proof".to_string()
        )
    );

    let eq_only = r#"
Termination warning: v_1 = exp(g, x) might cause non-termination.
--------------------------------------------------------------
Verification summary:

Observational equivalence is true.

--------------------------------------------------------------
"#;
    let rep_eq = parse_proverif_status(
        eq_only,
        "",
        Some(0),
        false,
        &[(
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
        false,
    );
    assert!(rep_eq.warnings.is_empty(), "Termination warning remains advisory on equiv-only proof");
    assert_eq!(rep_eq.advisories.len(), 1);
    assert_eq!(rep_eq.overall, OverallEngineStatus::Proved);

    // Fatal Warning: must fail closed
    let fatal = "Warning: Non-terminating rewrite rule.\nVerification summary:\nQuery not attacker(s_ok[]) is true.\n";
    let rep_f = parse_proverif_status(
        fatal,
        "",
        Some(0),
        false,
        &[(
            "attacker(s_ok)".to_string(),
            ObligationKind::SecurityAllTraces,
        )],
        false,
    );
    assert!(matches!(rep_f.overall, OverallEngineStatus::ModelIllformed(_)));

    // Unreachable sanity query (`not event(Never) is true.`) -> vacuity!
    let vac = "Verification summary:\nQuery not event(Never) is true.\n";
    let rep_v = parse_proverif_status(
        vac,
        "",
        Some(0),
        false,
        &[("event(Never)".to_string(), ObligationKind::ReachabilityQuery)],
        false,
    );
    assert!(matches!(rep_v.overall, OverallEngineStatus::ModelIllformed(_)));

    // cannot be proved -> UnknownNoProof (never Burnt!)
    let cp = "Verification summary:\nObservational equivalence cannot be proved.\n";
    let rep_cp = parse_proverif_status(
        cp,
        "",
        Some(0),
        false,
        &[(
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
        false,
    );
    assert!(matches!(
        rep_cp.overall,
        OverallEngineStatus::UnknownNoProof(_)
    ));

    // Leak query
    let leak = "\
-- Query not attacker(s_leak[]) in process 0.
The attacker has the message ~M = s_leak_1.
RESULT not attacker(s_leak[]) is false.
--------------------------------------------------------------
Verification summary:

Query not attacker(s_leak[]) is false.

--------------------------------------------------------------
";
    let rep_l = parse_proverif_status(
        leak,
        "",
        Some(0),
        false,
        &[(
            "attacker(s_leak)".to_string(),
            ObligationKind::SecurityAllTraces,
        )],
        false,
    );
    assert!(matches!(rep_l.overall, OverallEngineStatus::CandidateBurnt(_)));

    // Verbatim syntax error (exit 2)
    let syn = "File \"p_syntax.pv\", line 2, characters 1-7:\nError: Syntax error.\n";
    let rep_s = parse_proverif_status("", syn, Some(2), false, &[], false);
    assert!(matches!(rep_s.overall, OverallEngineStatus::ModelIllformed(_)));
}

#[test]
fn smtlib2_cryptoverif_and_lean4_parsers_fail_closed() {
    assert_eq!(
        parse_smtlib2_status("unsat\n", "", Some(0), false, true).overall,
        OverallEngineStatus::Proved
    );
    assert!(matches!(
        parse_smtlib2_status("unsat\n", "", Some(0), false, false).overall,
        OverallEngineStatus::ModelIllformed(_)
    ));
    assert!(matches!(
        parse_smtlib2_status("sat\n(model)\n", "", Some(0), false, true).overall,
        OverallEngineStatus::CandidateBurnt(_)
    ));
    assert_eq!(
        parse_smtlib2_status("unknown\n(:reason-unknown timeout)\n", "", Some(0), false, true)
            .overall,
        OverallEngineStatus::UnknownInconclusive("timeout".to_string())
    );

    let cv = "RESULT Proved secrecy of k up to probability 2^-128\nAll queries proved.\n";
    assert_eq!(
        parse_cryptoverif_status(cv, "", Some(0), false, &["secrecy of k".to_string()]).overall,
        OverallEngineStatus::Proved
    );
    let cv_fail = "RESULT Could not prove secrecy of k\n";
    assert!(matches!(
        parse_cryptoverif_status(cv_fail, "", Some(0), false, &["secrecy of k".to_string()])
            .overall,
        OverallEngineStatus::UnknownNoProof(_)
    ));

    let lean_ok = "'thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
    assert_eq!(
        parse_lean4_status(lean_ok, "", Some(0), false, "thm", &[]).overall,
        OverallEngineStatus::Proved
    );
    let lean_sorry = "'thm' depends on axioms: [propext, sorryAx]\n";
    assert_eq!(
        parse_lean4_status(lean_sorry, "", Some(0), false, "thm", &[]).overall,
        OverallEngineStatus::Admitted(vec!["sorryAx".to_string()])
    );
    let lean_native = "'thm' depends on axioms: [Lean.ofReduceBool]\n";
    assert_eq!(
        parse_lean4_status(lean_native, "", Some(0), false, "thm", &[]).overall,
        OverallEngineStatus::Admitted(vec!["Lean.ofReduceBool".to_string()])
    );
}

#[test]
fn rt_w5_02_parsers_block_partial_deconst_quant_spoof_missing_summary_and_unclosed_lean() {
    // 1. Tamarin partial deconstructions on same line as WARNING / wellformedness failed
    let tam_warn = "/* WARNING: the following wellformedness checks failed! partial deconstructions left */\nsummary of summaries:\n  sec_ok (all-traces): verified (1 steps)\n";
    let rep_tw = parse_tamarin_status(
        tam_warn,
        "",
        Some(0),
        false,
        &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
    );
    assert!(matches!(rep_tw.overall, OverallEngineStatus::ModelIllformed(_)));

    // 2. Tamarin quantifier spoofing: SecurityAllTraces / Equivalence printed as exists-trace
    let spoof = "summary of summaries:\n  sec_ok (exists-trace): verified (1 steps)\n";
    let rep_sp = parse_tamarin_status(
        spoof,
        "",
        Some(0),
        false,
        &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
    );
    assert!(matches!(rep_sp.overall, OverallEngineStatus::ModelIllformed(_)));

    let spoof_eq = "summary of summaries:\n  Observational_equivalence (exists-trace): verified (1 steps)\n";
    let rep_eq = parse_tamarin_status(
        spoof_eq,
        "",
        Some(0),
        false,
        &[(
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
    );
    assert!(matches!(rep_eq.overall, OverallEngineStatus::ModelIllformed(_)));

    // 3. ProVerif warning suppression bypasses
    let pv_mixed = "Termination warning: foo. Error: bad rewrite.\nVerification summary:\nQuery not attacker(s[]) is true.\n";
    let rep_pm = parse_proverif_status(
        pv_mixed,
        "",
        Some(0),
        false,
        &[("attacker(s)".to_string(), ObligationKind::SecurityAllTraces)],
        false,
    );
    assert!(matches!(rep_pm.overall, OverallEngineStatus::ModelIllformed(_)));

    let pv_cap = "Termination Warning: non-terminating rule.\nVerification summary:\nQuery not attacker(s[]) is true.\n";
    let rep_pc = parse_proverif_status(
        pv_cap,
        "",
        Some(0),
        false,
        &[("attacker(s)".to_string(), ObligationKind::SecurityAllTraces)],
        false,
    );
    assert!(matches!(rep_pc.overall, OverallEngineStatus::ModelIllformed(_)));

    // 4. ProVerif missing `Verification summary:` must NEVER return Proved via RESULT fallback
    let pv_trunc = "RESULT not attacker(s[]) is true.\n";
    let rep_pt = parse_proverif_status(
        pv_trunc,
        "",
        Some(0),
        false,
        &[("attacker(s)".to_string(), ObligationKind::SecurityAllTraces)],
        false,
    );
    assert!(matches!(
        rep_pt.overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));

    // 5. Lean 4 unclosed / unbalanced `depends on axioms: [` must NOT return Proved
    let lean_unclosed = "'thm' depends on axioms: [propext, sorryAx\n";
    assert!(matches!(
        parse_lean4_status(lean_unclosed, "", Some(0), false, "thm", &[]).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
    let lean_nested = "'thm' depends on axioms: [propext, [Quot.sound]]\n";
    assert!(matches!(
        parse_lean4_status(lean_nested, "", Some(0), false, "thm", &[]).overall,
        OverallEngineStatus::UnknownInconclusive(_)
    ));
}

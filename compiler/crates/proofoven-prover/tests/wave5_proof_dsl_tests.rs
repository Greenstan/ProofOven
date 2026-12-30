//! Wave 5 Track B proof-DSL regressions:
//! PRF-07 (structured refine), PRF-08 (closed case kinds + declared simulators),
//! PRF-10 (`===` replay-only + missing stat loss), PRF-23 (tactic aliases),
//! PRF-24 (single admit warning), PRF-25 (`bad_event using lemma`),
//! PRF-27 (`Pr[...]`/`|...|` notation cannot carry proof weight).

use proofoven_ir::{lower_and_check, OvenVerdict, Severity};
use proofoven_prover::{prove_ir, ProverConfig, ProverReport, RefineProfile, SecurityMetric};
use proofoven_syntax::{parse, TopDecl};

fn compile(src: &str) -> (proofoven_ir::CompileResult, ProverReport) {
    let ast = parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    let rep = prove_ir(&compiled.ir, &ProverConfig::default());
    (compiled, rep)
}

fn all_report_diags(rep: &ProverReport) -> Vec<&proofoven_ir::DiagnosticEnvelope> {
    let mut out: Vec<_> = rep.diagnostics.iter().collect();
    for t in &rep.theorems {
        for d in &t.diagnostics {
            out.push(d);
        }
    }
    out
}

fn base_games() -> &'static str {
    r#"
level L2
game G0:
  return 0
game G1:
  return 0
"#
}

#[test]
fn prf07_refine_is_structured_and_strictly_validated() {
    // Unknown top-level field.
    let err = parse(&format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\nrefine t:\n  unknown_key: whatever\n",
        base_games()
    ))
    .expect_err("unknown refine field must be rejected");
    assert!(
        err.iter().any(|e| e.message.contains("unknown refine field")),
        "unexpected parse errors: {err:?}"
    );

    // Unknown profile/params key.
    for (field, line, needle) in [
        ("profile", "  bogus = 1", "unknown refine `profile` key"),
        ("params", "  bogus = 1", "unknown refine `params` key"),
    ] {
        let err = parse(&format!(
            "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\nrefine t:\n  {field}: {line}\n",
            base_games()
        ))
        .expect_err("unknown refine key must be rejected");
        assert!(
            err.iter().any(|e| e.message.contains(needle)),
            "{field}: unexpected parse errors: {err:?}"
        );
    }

    // Invalid metric must not be coerced to BrFixed.
    let err = parse(&format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\nrefine t:\n  profile: metric = banana\n",
        base_games()
    ))
    .expect_err("invalid metric must be rejected");
    assert!(
        err.iter().any(|e| e.message.contains("invalid refine metric")),
        "unexpected parse errors: {err:?}"
    );

    // Strict target parsing.
    for bad_target in [
        "classical many bits",
        "classical 128 bananas",
        "classical 128 bits extra",
        "quantum -5 bits",
    ] {
        let src = format!(
            "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\nrefine t:\n  target: {bad_target}\n",
            base_games()
        );
        assert!(
            parse(&src).is_err(),
            "bad target `{bad_target}` must be rejected"
        );
    }

    // Valid structured refine blocks still parse and populate the profile.
    let src = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\nrefine t:\n  profile: delta = 1024, q_H = 2^40, metric = mw-workfactor\n  target: quantum 128 bits\n  params: G = P384, cipher = AES-128\n  estimators:\n    DDH(G) = PollardRho\n    DLOG(G) = PollardRho\n",
        base_games()
    );
    let ast = parse(&src).expect("valid refine must parse");
    let body = ast
        .items
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Refine { body, .. } => Some(body.clone()),
            _ => None,
        })
        .expect("refine block present");
    let prof = RefineProfile::from_refine_stmts(&body, &ast.source);
    assert_eq!(prof.target_bits, Some(128.0));
    assert!(prof.quantum_target);
    assert_eq!(prof.metric, Some(SecurityMetric::MwWorkfactor));
    assert_eq!(prof.delta, Some(1024.0));
    assert_eq!(prof.group_param.as_deref(), Some("Curve.P384"));
    assert_eq!(prof.estimators.get("DDH(G)").map(String::as_str), Some("PollardRho"));

    // Bare `128 bits` remains valid and means classical.
    let bare = parse(&format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\nrefine t:\n  target: 128 bits\n",
        base_games()
    ))
    .expect("bare target must parse");
    let body = bare
        .items
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Refine { body, .. } => Some(body.clone()),
            _ => None,
        })
        .unwrap();
    let prof = RefineProfile::from_refine_stmts(&body, &bare.source);
    assert_eq!(prof.target_bits, Some(128.0));
    assert!(!prof.quantum_target);

    // Duplicate refine blocks for the same target are rejected.
    let dup = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\nrefine t:\n  target: classical 128 bits\nrefine t:\n  target: classical 256 bits\n",
        base_games()
    );
    let (compiled, _) = compile(&dup);
    assert!(
        compiled
            .diagnostics
            .iter()
            .any(|d| d.code == "E_DUPLICATE_DECL" && d.message.contains("duplicate refine block")),
        "expected E_DUPLICATE_DECL for duplicate refine, got {:?}",
        compiled.diagnostics
    );
}

#[test]
fn prf08_case_kinds_are_closed_and_using_requires_declared_simulator() {
    let bad_case = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  case typo:\n    G0 ~> G1 by egg\n",
        base_games()
    );
    let err = parse(&bad_case).expect_err("unknown case kind must be rejected");
    assert!(
        err.iter().any(|e| e.message.contains("unknown case kind")),
        "unexpected parse errors: {err:?}"
    );

    let missing_sim = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  case corrupt(A) using NotDeclaredSim:\n    G0 ~> G1 by egg\n",
        base_games()
    );
    let (compiled, rep) = compile(&missing_sim);
    let diag = compiled
        .diagnostics
        .iter()
        .find(|d| d.code == "E_NAME_UNDEFINED")
        .or_else(|| all_report_diags(&rep).into_iter().find(|d| d.code == "E_NAME_UNDEFINED"))
        .unwrap_or_else(|| panic!("expected E_NAME_UNDEFINED for undeclared simulator: {:?}", compiled.diagnostics));
    assert_eq!(diag.severity, Severity::Error);
    assert_eq!(diag.verdict_impact, OvenVerdict::Underbaked);
    assert!(diag.message.contains("NotDeclaredSim"), "{}", diag.message);
    assert_eq!(rep.theorems[0].verdict, OvenVerdict::Underbaked);

    let declared_sim = format!(
        "{}simulator Sim_A for G0 realizing G1:\n  output 0\n\ntheorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  case corrupt(A) using Sim_A:\n    G0 ~> G1 by egg\n",
        base_games()
    );
    let (compiled, _rep) = compile(&declared_sim);
    assert!(
        !compiled.diagnostics.iter().any(|d| d.code == "E_NAME_UNDEFINED"),
        "declared simulator must resolve: {:?}",
        compiled.diagnostics
    );
}

#[test]
fn prf10_perfect_equivalence_only_accepts_replay_and_stat_hops_need_loss() {
    // R2-UX-04: Zero-loss `stat_tvd | loss: 0` on `===` must NOT falsely burn with
    // `E_PROVER_PERF_NONZERO_BOUND`; at L2 it degrades to `ParBaked` via unchecked tactic.
    let perf_stat_zero = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by stat_tvd (x) | loss: 0\n",
        base_games()
    );
    let (_compiled, rep_zero) = compile(&perf_stat_zero);
    let thm_zero = &rep_zero.theorems[0];
    assert_eq!(thm_zero.verdict, OvenVerdict::ParBaked);
    assert!(
        !thm_zero
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_PERF_NONZERO_BOUND"),
        "zero-loss stat_tvd on === must not emit E_PROVER_PERF_NONZERO_BOUND: {:?}",
        thm_zero.diagnostics
    );

    // Non-zero loss on `===` MUST still burn with `E_PROVER_PERF_NONZERO_BOUND`!
    let perf_stat_nonzero = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by stat_tvd (x) | loss: 1 / 2^128\n",
        base_games()
    );
    let (_compiled, rep) = compile(&perf_stat_nonzero);
    let thm = &rep.theorems[0];
    assert_eq!(thm.verdict, OvenVerdict::Burnt);
    assert!(
        thm.diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_PERF_NONZERO_BOUND" && d.message.contains("stat_tvd")),
        "expected E_PROVER_PERF_NONZERO_BOUND for nonzero stat_tvd on ===: {:?}",
        thm.diagnostics
    );

    let missing_loss = format!(
        "{}theorem t\n  claim: G0 ~= G1\n  bound: 1 / 2^128\nproof:\n  G0 ~> G1 by stat_tvd (x)\n",
        base_games()
    );
    let (_compiled, rep) = compile(&missing_loss);
    let thm = &rep.theorems[0];
    assert_eq!(thm.verdict, OvenVerdict::Burnt);
    assert!(
        thm.diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_STAT_TVD_INVALID_LOSS" && d.message.contains("missing loss")),
        "expected missing-loss error: {:?}",
        thm.diagnostics
    );
}

#[test]
fn prf23_tactic_aliases_warn_and_still_work() {
    let rewrite_src = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by rewrite\n",
        base_games()
    );
    let ast = parse(&rewrite_src).expect("rewrite alias parses");
    let compiled = lower_and_check(ast);
    let warn = compiled
        .diagnostics
        .iter()
        .find(|d| d.code == "W_DEPRECATED_ATTR")
        .unwrap_or_else(|| panic!("expected deprecation warning for rewrite: {:?}", compiled.diagnostics));
    assert_eq!(warn.severity, Severity::Warning);
    assert!(warn.message.contains("rewrite") && warn.message.contains("egg"));

    let auto_src = format!(
        "{}theorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg(auto)\n",
        base_games()
    );
    let ast = parse(&auto_src).expect("egg(auto) parses");
    let compiled = lower_and_check(ast);
    assert!(
        compiled
            .diagnostics
            .iter()
            .any(|d| d.code == "W_DEPRECATED_ATTR" && d.message.contains("auto") && d.message.contains("canonicalize")),
        "expected deprecation warning for auto argument: {:?}",
        compiled.diagnostics
    );
    let rep = prove_ir(&compiled.ir, &ProverConfig::default());
    assert_ne!(rep.verdict, OvenVerdict::Burnt, "alias must remain accepted: {:?}", rep.diagnostics);
}

#[test]
fn prf24_admit_warns_only_once_at_l2() {
    let src = format!(
        "{}theorem t\n  claim: G0 ~= G1\n  bound: 0\nproof:\n  G0 ~> G1 by admit(\"todo\")\n",
        base_games()
    );
    let (compiled, rep) = compile(&src);
    let total = compiled
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_ADMIT_HOP")
        .count()
        + all_report_diags(&rep)
            .iter()
            .filter(|d| d.code == "W_ADMIT_HOP")
            .count();
    assert_eq!(total, 1, "W_ADMIT_HOP must be emitted once at L2");
}

#[test]
fn prf25_bad_event_requires_using_lemma_outside_slice2_form() {
    let src = format!(
        "{}theorem t\n  claim: G0 ~= G1\n  bound: 1 / 2^128\nproof:\n  G0 ~> G1 by bad_event(bad) | loss: 1 / 2^128\n",
        base_games()
    );
    let (_compiled, rep) = compile(&src);
    let thm = &rep.theorems[0];
    assert_eq!(thm.verdict, OvenVerdict::Burnt);
    assert!(
        thm.diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNSAT_OBLIGATION" && d.message.contains("using <bound_lemma>")),
        "expected missing-lemma error: {:?}",
        thm.diagnostics
    );

    let with_lemma = format!(
        "{}lemma bad_lemma\n  bound: Pr[bad] <= 1 / 2^128\nproof:\n  by stat_tvd (x) | loss: 0\ntheorem t\n  claim: G0 ~= G1\n  bound: 1 / 2^128\nproof:\n  G0 ~> G1 by bad_event(bad) using bad_lemma | loss: 1 / 2^128\n",
        base_games()
    );
    let (_compiled, rep) = compile(&with_lemma);
    let thm = &rep.theorems[0];
    assert!(
        !thm.diagnostics.iter().any(|d| d.code == "E_PROVER_UNSAT_OBLIGATION"),
        "declared `using` lemma must satisfy bad_event obligation: {:?}",
        thm.diagnostics
    );
}

#[test]
fn prf27_prob_and_card_cannot_carry_proof_weight() {
    for (bound, body) in [
        ("Pr[Abort]", "  G0 ~> G1 by egg"),
        ("1 / 2^128", "  G0 ~> G1 by stat_tvd (x) | loss: Pr[Abort]"),
        ("1 / 2^128", "  G0 ~> G1 by stat_tvd (x) | loss: |S|"),
    ] {
        let src = format!(
            "{}theorem t\n  claim: G0 ~= G1\n  bound: {bound}\nproof:\n{body}\n",
            base_games()
        );
        let (_compiled, rep) = compile(&src);
        let diags = all_report_diags(&rep);
        assert!(
            diags.iter().any(|d| d.code == "E_TYPE_MISMATCH"),
            "expected E_TYPE_MISMATCH for Prob/Card proof weight (bound={bound}, body={body}): {diags:?}"
        );
        assert_eq!(rep.theorems[0].verdict, OvenVerdict::Burnt);
    }

    // Documented lemma notation `bound: Pr[event] <= RHS` remains valid.
    let notation = format!(
        "{}lemma bound_lemma\n  bound: Pr[event] <= 1 / 2^128\nproof:\n  by stat_tvd (x)\ntheorem t\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg\n",
        base_games()
    );
    let (compiled, _rep) = compile(&notation);
    assert!(
        !compiled.diagnostics.iter().any(|d| d.code == "E_TYPE_MISMATCH"),
        "Pr[...] as lemma bound notation must remain allowed: {:?}",
        compiled.diagnostics
    );
}

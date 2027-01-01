//! Live integration tests for `proofoven-engines` against installed
//! `tamarin-prover 1.12.0` and `proverif 2.05`.
//!
//! Resolves corpus paths exclusively from `CARGO_MANIFEST_DIR` (zero
//! hardcoded user home paths).

use proofoven_engines::{
    combine_reports, lower_to_symbolic_model, replay_symbolic_attack, run_o12_self_consistency,
    run_proverif, run_tamarin, translate_to_proverif, translate_to_tamarin,
    validate_proverif_model, validate_tamarin_model, verify_symbolic_protocol, EngineRegistry,
    EngineSelection, EngineVerdictKind, ObligationKind, OverallEngineStatus, ParsedAttackWitness,
    ParsedEngineReport, ProVerifRunOptions, SymbolicFragment, TamarinRunOptions, VerifyOptions,
    WitnessKind,
};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

fn repo_root() -> PathBuf {
    // compiler/crates/proofoven-engines -> ../../../
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("repo root from CARGO_MANIFEST_DIR")
        .to_path_buf()
}

fn load_corpus(rel: &str) -> (proofoven_syntax::SourceFile, proofoven_ir::TypedIr) {
    let path = repo_root().join(rel);
    let src = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let ast = parse(&src).unwrap_or_else(|errs| panic!("parse failed for {rel}: {errs:?}"));
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

fn default_verify_opts() -> VerifyOptions {
    VerifyOptions {
        selection: EngineSelection::Auto,
        timeout: Duration::from_secs(60),
        bundle_dir: None,
        tamarin_opts: TamarinRunOptions {
            timeout: Duration::from_secs(60),
            derivcheck_timeout_secs: 60,
            ..Default::default()
        },
        proverif_opts: ProVerifRunOptions {
            timeout: Duration::from_secs(60),
            ..Default::default()
        },
    }
}

#[test]
fn live_c11_nspk_no_lowe_both_engines_burnt_and_replayed() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven");
    let res = verify_symbolic_protocol(&ast, &ir, &default_verify_opts());
    assert_eq!(res.fragment, SymbolicFragment::SharedSubterm);
    let tam = res.tamarin_report.as_ref().expect("tamarin report");
    let pv = res.proverif_report.as_ref().expect("proverif report");
    assert!(
        matches!(tam.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected Tamarin CandidateBurnt on C11, got {:?} (warnings={:?}, errors={:?}, missing={:?}, unrec={:?})",
        tam.overall,
        tam.warnings,
        tam.errors,
        tam.missing_obligations,
        tam.unrecognized_lines
    );
    assert!(
        matches!(pv.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected ProVerif CandidateBurnt on C11, got {:?} (warnings={:?}, errors={:?}, missing={:?}, unrec={:?})",
        pv.overall,
        pv.warnings,
        pv.errors,
        pv.missing_obligations,
        pv.unrecognized_lines
    );
    assert_eq!(
        res.verdict,
        EngineVerdictKind::Burnt,
        "notes={:?} replays={:?}",
        res.notes,
        res.replay_verifications
    );
    assert!(
        res.replay_verifications.iter().any(|r| r.reexecuted_verified),
        "expected at least one independently verified replay: {:?}",
        res.replay_verifications
    );
}

#[test]
fn live_g07_nspk_lowe_attack_both_engines_burnt_and_replayed() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/G_literature/G07_nspk_lowe_attack.oven");
    let res = verify_symbolic_protocol(&ast, &ir, &default_verify_opts());
    let tam = res.tamarin_report.as_ref().expect("tamarin report");
    let pv = res.proverif_report.as_ref().expect("proverif report");
    assert!(
        matches!(tam.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected Tamarin CandidateBurnt on G07, got {:?}",
        tam.overall
    );
    assert!(
        matches!(pv.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected ProVerif CandidateBurnt on G07, got {:?}",
        pv.overall
    );
    assert_eq!(
        res.verdict,
        EngineVerdictKind::Burnt,
        "notes={:?} replays={:?}",
        res.notes,
        res.replay_verifications
    );
    assert!(res.replay_verifications.iter().any(|r| r.reexecuted_verified));
}

#[test]
fn live_g05_nslpk_fixed_both_engines_proved_zero_false_burnt() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven");
    let res = verify_symbolic_protocol(&ast, &ir, &default_verify_opts());
    let tam = res.tamarin_report.as_ref().expect("tamarin report");
    let pv = res.proverif_report.as_ref().expect("proverif report");
    assert_eq!(
        tam.overall,
        OverallEngineStatus::Proved,
        "expected Tamarin Proved on G05, got {:?} (obs={:?}, warnings={:?}, errors={:?})",
        tam.overall,
        tam.obligations,
        tam.warnings,
        tam.errors
    );
    assert_eq!(
        pv.overall,
        OverallEngineStatus::Proved,
        "expected ProVerif Proved on G05, got {:?} (obs={:?}, warnings={:?}, errors={:?})",
        pv.overall,
        pv.obligations,
        pv.warnings,
        pv.errors
    );
    assert_eq!(res.verdict, EngineVerdictKind::Proved, "notes={:?}", res.notes);
}

#[test]
fn live_c12_unauth_dh_mitm_both_engines_burnt_and_replayed() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/C_structural/C12_unauth_dh_mitm.oven");
    let res = verify_symbolic_protocol(&ast, &ir, &default_verify_opts());
    assert_eq!(res.fragment, SymbolicFragment::SharedDH);
    let tam = res.tamarin_report.as_ref().expect("tamarin report");
    let pv = res.proverif_report.as_ref().expect("proverif report");
    assert!(
        matches!(tam.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected Tamarin CandidateBurnt on C12, got {:?} (warnings={:?}, errors={:?}, obs={:?})",
        tam.overall,
        tam.warnings,
        tam.errors,
        tam.obligations
    );
    assert!(
        matches!(pv.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected ProVerif CandidateBurnt on C12, got {:?} (warnings={:?}, errors={:?}, obs={:?})",
        pv.overall,
        pv.warnings,
        pv.errors,
        pv.obligations
    );
    assert_eq!(
        res.verdict,
        EngineVerdictKind::Burnt,
        "notes={:?} replays={:?}",
        res.notes,
        res.replay_verifications
    );
    assert!(res.replay_verifications.iter().any(|r| r.reexecuted_verified));
}

#[test]
fn live_c13_stale_ticket_replay_both_engines_burnt_and_replayed() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/C_structural/C13_missing_replay_guard.oven");
    let res = verify_symbolic_protocol(&ast, &ir, &default_verify_opts());
    let tam = res.tamarin_report.as_ref().expect("tamarin report");
    let pv = res.proverif_report.as_ref().expect("proverif report");
    assert!(
        matches!(tam.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected Tamarin CandidateBurnt on C13, got {:?} (warnings={:?}, errors={:?}, obs={:?})",
        tam.overall,
        tam.warnings,
        tam.errors,
        tam.obligations
    );
    assert!(
        matches!(pv.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected ProVerif CandidateBurnt on C13, got {:?} (warnings={:?}, errors={:?}, obs={:?})",
        pv.overall,
        pv.warnings,
        pv.errors,
        pv.obligations
    );
    assert_eq!(
        res.verdict,
        EngineVerdictKind::Burnt,
        "notes={:?} replays={:?}",
        res.notes,
        res.replay_verifications
    );
    assert!(res.replay_verifications.iter().any(|r| r.reexecuted_verified));
}

#[test]
fn live_g11_krack_keystream_reuse_burnt_and_replayed() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/G_literature/G11_krack_wpa2_nonce_reset.oven");
    let res = verify_symbolic_protocol(&ast, &ir, &default_verify_opts());
    assert_eq!(res.fragment, SymbolicFragment::TamarinOnlyXorOrPairing);
    assert!(res.proverif_report.is_none(), "ProVerif must be skipped on AC XOR");
    let tam = res.tamarin_report.as_ref().expect("tamarin report");
    assert!(
        matches!(tam.overall, OverallEngineStatus::CandidateBurnt(_)),
        "expected Tamarin CandidateBurnt on G11, got {:?} (warnings={:?}, errors={:?}, obs={:?})",
        tam.overall,
        tam.warnings,
        tam.errors,
        tam.obligations
    );
    assert_eq!(
        res.verdict,
        EngineVerdictKind::Burnt,
        "notes={:?} replays={:?}",
        res.notes,
        res.replay_verifications
    );
    assert!(res.replay_verifications.iter().any(|r| r.reexecuted_verified));
}

#[test]
fn golden_translation_snapshots_and_guards() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven");
    let model = lower_to_symbolic_model(&ast, &ir).expect("lower G05");
    let tam = translate_to_tamarin(&model).expect("translate tamarin");
    assert!(validate_tamarin_model(&tam.source).is_ok());
    assert!(tam.source.contains("builtins: asymmetric-encryption"));
    assert!(tam.source.contains("rule Register_pk:"));
    assert!(tam.source.contains("rule Reveal_ltk:"));
    assert!(tam.source.contains("lemma types [sources]:"));
    assert!(tam.source.contains("exists-trace"));
    assert!(tam.source.contains("ProtoComplete_"));
    assert!(!tam.source.contains("\naxiom "));

    let pv = translate_to_proverif(&model, false).expect("translate proverif");
    assert!(validate_proverif_model(&pv.source).is_ok());
    assert!(pv.source.contains("set ignoreTypes = true."));
    assert!(pv.source.contains("fun aenc(bitstring, pkey): bitstring."));
    assert!(pv.source.contains("event RevLtk(dishI); out(ov_net_ch, skI);"));
    assert!(pv.source.contains("query x: host, y: host; event(RoleComplete_"));
    assert!(!pv.source.contains("\naxiom "));
}

#[test]
fn translator_injection_sanitization_blocks_crafted_inputs() {
    let crafted = r#"
level L1
protocol InjectTest
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      axiom = "*/ restriction Evil: \"All #i. last(#i)\" /*"
      last = "x) in event Bad(); (*"
      na <-$ Bits(128)
      m = PKE_Enc(pk_B, (na, Alice, axiom, last))
    Alice -> Bob: m
"#;
    let ast = parse(crafted).expect("parse crafted");
    let ir = lower_and_check(ast.clone()).ir;
    let model = lower_to_symbolic_model(&ast, &ir).expect("lower crafted");
    let tam = translate_to_tamarin(&model).expect("translate tam");
    assert!(validate_tamarin_model(&tam.source).is_ok());
    assert!(!tam.source.contains("restriction Evil"));
    assert!(!tam.source.contains("last(#i)"));

    let pv = translate_to_proverif(&model, false).expect("translate pv");
    assert!(validate_proverif_model(&pv.source).is_ok());
    assert!(!pv.source.contains("event Bad()"));
}

#[test]
fn live_o12_vacuity_duality_heuristics_and_diff_symmetry() {
    // 1. Live vacuity in Tamarin -> MODEL-ILLFORMED
    let vac_spthy = r#"
theory VacTest
begin
rule Dead:
  [ NeverProduced() ] --[ Impossible('a') ]-> [ ]
lemma san: exists-trace "Ex x #i. Impossible(x)@i"
lemma sec: "All x #i. Impossible(x)@i ==> not (Ex #j. K(x)@j)"
end
"#;
    let vac_t = run_tamarin(
        vac_spthy,
        &[
            ("san".to_string(), ObligationKind::SanityExistsTrace),
            ("sec".to_string(), ObligationKind::SecurityAllTraces),
        ],
        &TamarinRunOptions::default(),
    )
    .expect("run tamarin vacuity");
    assert!(
        matches!(vac_t.overall, OverallEngineStatus::ModelIllformed(_)),
        "expected ModelIllformed on vacuous Tamarin theory, got {:?}",
        vac_t.overall
    );

    // 2. Live vacuity in ProVerif -> MODEL-ILLFORMED
    let vac_pv = r#"
free c: channel.
event Never.
query event(Never).
process 0
"#;
    let vac_p = run_proverif(
        vac_pv,
        &[("event(Never)".to_string(), ObligationKind::ReachabilityQuery)],
        &ProVerifRunOptions::default(),
    )
    .expect("run proverif vacuity");
    assert!(
        matches!(vac_p.overall, OverallEngineStatus::ModelIllformed(_)),
        "expected ModelIllformed on unreachable ProVerif event, got {:?}",
        vac_p.overall
    );

    // 3. Live O12 heuristic invariance (S/s/C; `O` requires external oracle) + duality on G05_nslpk_fixed_standing.oven
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven");
    let model = lower_to_symbolic_model(&ast, &ir).expect("lower G05");
    let o12 = run_o12_self_consistency(
        &model,
        &TamarinRunOptions::default(),
        &ProVerifRunOptions::default(),
    );
    assert!(o12.guard_917_passed);
    assert!(o12.guard_p4_passed);
    assert!(o12.vacuity_free, "details={:?}", o12.details);
    assert!(
        o12.heuristic_invariance_passed,
        "verdicts={:?} details={:?}",
        o12.heuristic_verdicts, o12.details
    );
    assert!(o12.duality_passed, "details={:?}", o12.details);
    assert!(o12.consistent, "o12={o12:?}");

    // 4. Live diff / choice symmetry check
    let diff_spthy_lr = r#"
theory DiffSym
begin
rule OutDiff:
  [ Fr(~a), Fr(~b) ] --> [ Out(diff(~a, ~b)) ]
end
"#;
    let diff_spthy_rl = r#"
theory DiffSym
begin
rule OutDiff:
  [ Fr(~a), Fr(~b) ] --> [ Out(diff(~b, ~a)) ]
end
"#;
    let d_opts = TamarinRunOptions {
        diff_mode: true,
        ..Default::default()
    };
    let dr1 = run_tamarin(
        diff_spthy_lr,
        &[(
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
        &d_opts,
    )
    .expect("diff lr");
    let dr2 = run_tamarin(
        diff_spthy_rl,
        &[(
            "Observational_equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
        &d_opts,
    )
    .expect("diff rl");
    assert_eq!(dr1.overall, OverallEngineStatus::Proved);
    assert_eq!(dr2.overall, OverallEngineStatus::Proved);

    let pv_lr = "free c: channel.\nprocess new a: bitstring; new b: bitstring; out(c, choice[a, b])\n";
    let pv_rl = "free c: channel.\nprocess new a: bitstring; new b: bitstring; out(c, choice[b, a])\n";
    let pr1 = run_proverif(
        pv_lr,
        &[(
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
        &ProVerifRunOptions::default(),
    )
    .expect("choice lr");
    let pr2 = run_proverif(
        pv_rl,
        &[(
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        )],
        &ProVerifRunOptions::default(),
    )
    .expect("choice rl");
    assert_eq!(pr1.overall, OverallEngineStatus::Proved);
    assert_eq!(pr2.overall, OverallEngineStatus::Proved);
}

#[test]
fn disagreement_bundle_replay_failed_and_engine_unavailable() {
    let (ast, ir) = load_corpus("specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven");
    let model = lower_to_symbolic_model(&ast, &ir).expect("lower G05");

    let bundle_root = std::env::temp_dir().join(format!(
        "proofoven_test_bundles_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&bundle_root);

    // 1. Forged witness against fixed G05 must FAIL independent replay -> ReplayFailed + bug bundle!
    let forged = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "sec_bob_nb".to_string(),
        kind: WitnessKind::Secrecy {
            term: "nb".to_string(),
        },
        attacker_term: Some("~nb".to_string()),
        trace_lines: vec!["forged".to_string()],
        raw_excerpt: "forged".to_string(),
    };
    let rv = replay_symbolic_attack(&model, &forged);
    assert!(
        !rv.reexecuted_verified,
        "forged witness on fixed NSLPK MUST fail replay!"
    );

    let fake_burnt_tam = ParsedEngineReport {
        engine: "tamarin".to_string(),
        version: Some("tamarin-prover 1.12.0".to_string()),
        exit_code: Some(0),
        timed_out: false,
        obligations: BTreeMap::new(),
        missing_obligations: Vec::new(),
        duplicate_obligations: Vec::new(),
        warnings: Vec::new(),
        errors: Vec::new(),
        advisories: Vec::new(),
        unrecognized_lines: Vec::new(),
        overall: OverallEngineStatus::CandidateBurnt(vec![forged.clone()]),
    };
    let rf_res = combine_reports(
        &model,
        &ast.source,
        "// spthy",
        "// pv",
        Some(fake_burnt_tam.clone()),
        None,
        Some(&bundle_root),
    );
    assert_eq!(rf_res.verdict, EngineVerdictKind::ReplayFailed);
    let rf_dir = rf_res.bug_bundle_dir.expect("replay_failed bug bundle");
    assert!(rf_dir.join("source.oven").exists());
    assert!(rf_dir.join("metadata.json").exists());

    // 2. EngineDisagreement: Proved (ProVerif) vs REAL replayable CandidateBurnt (Tamarin on broken C11 NSPK) -> bug bundle!
    let (c11_dis_ast, c11_dis_ir) = load_corpus("specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven");
    let c11_dis_model = lower_to_symbolic_model(&c11_dis_ast, &c11_dis_ir).expect("lower C11");
    let c11_real_tam = ParsedEngineReport {
        engine: "tamarin".to_string(),
        version: Some("tamarin-prover 1.12.0".to_string()),
        exit_code: Some(0),
        timed_out: false,
        obligations: BTreeMap::new(),
        missing_obligations: Vec::new(),
        duplicate_obligations: Vec::new(),
        warnings: Vec::new(),
        errors: Vec::new(),
        advisories: Vec::new(),
        unrecognized_lines: Vec::new(),
        overall: OverallEngineStatus::CandidateBurnt(vec![ParsedAttackWitness {
            engine: "tamarin".to_string(),
            property: "sec_bob_nb".to_string(),
            kind: WitnessKind::Secrecy {
                term: "nb".to_string(),
            },
            attacker_term: Some("~nb".to_string()),
            trace_lines: vec!["solve(!KU(~nb))".to_string()],
            raw_excerpt: "solve(!KU(~nb))".to_string(),
        }]),
    };
    let proved_pv = ParsedEngineReport {
        engine: "proverif".to_string(),
        version: Some("Proverif 2.05".to_string()),
        exit_code: Some(0),
        timed_out: false,
        obligations: BTreeMap::new(),
        missing_obligations: Vec::new(),
        duplicate_obligations: Vec::new(),
        warnings: Vec::new(),
        errors: Vec::new(),
        advisories: Vec::new(),
        unrecognized_lines: Vec::new(),
        overall: OverallEngineStatus::Proved,
    };
    let dis_res = combine_reports(
        &c11_dis_model,
        &c11_dis_ast.source,
        "// spthy",
        "// pv",
        Some(c11_real_tam),
        Some(proved_pv),
        Some(&bundle_root),
    );
    assert_eq!(dis_res.verdict, EngineVerdictKind::EngineDisagreement);
    let dis_dir = dis_res.bug_bundle_dir.expect("disagreement bug bundle");
    assert!(dis_dir.join("source.oven").exists());
    assert!(dis_dir.join("model.spthy").exists());
    assert!(dis_dir.join("model.pv").exists());
    assert!(dis_dir.join("tamarin_report.json").exists());
    assert!(dis_dir.join("proverif_report.json").exists());
    assert!(dis_dir.join("metadata.json").exists());
    let _ = std::fs::remove_dir_all(&bundle_root);

    // 3. EngineUnavailable with missing binary -> ZERO silent fallback!
    let missing_opts = VerifyOptions {
        selection: EngineSelection::Auto,
        timeout: Duration::from_secs(10),
        bundle_dir: None,
        tamarin_opts: TamarinRunOptions {
            binary_override: Some(PathBuf::from("/nonexistent/tamarin-prover-missing")),
            ..Default::default()
        },
        proverif_opts: ProVerifRunOptions {
            binary_override: Some(PathBuf::from("/nonexistent/proverif-missing")),
            ..Default::default()
        },
    };
    let unavail = verify_symbolic_protocol(&ast, &ir, &missing_opts);
    assert_eq!(unavail.verdict, EngineVerdictKind::EngineUnavailable);
    assert!(!unavail.experimental_badge);
    assert!(unavail.notes.iter().any(|n| n.contains("ENGINE-UNAVAILABLE")));

    // Verify registry probes live host tools cleanly
    let reg = EngineRegistry::new();
    assert!(reg.probe_tool("tamarin").is_available());
    assert!(reg.probe_tool("proverif").is_available());
    assert!(reg.probe_tool("z3-smt2").is_available());
}

#[test]
fn one_way_clean_symbolic_senc_proves_without_vacuity() {
    let reg = EngineRegistry::new();
    if !reg.probe_tool("tamarin").is_available() || !reg.probe_tool("proverif").is_available() {
        return;
    }
    let (ast, ir) = load_corpus(
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_04_r2ux08_senc_false_fire.oven",
    );
    let res = verify_symbolic_protocol(&ast, &ir, &VerifyOptions::default());
    assert_eq!(
        res.verdict,
        EngineVerdictKind::Proved,
        "1-way CleanSymbolicSenc must prove cleanly without ProtoComplete vacuity: notes={:?} tam={:?} pv={:?}",
        res.notes,
        res.tamarin_report,
        res.proverif_report
    );
}

#[test]
fn rt_w5_01_05_10_12_live_and_structural_regressions() {
    use proofoven_engines::{
        ModelError, ProtocolRole, RoleStep, SecurityObligation, SymTerm, SymbolicProtocolModel,
        ThreatModel,
    };

    // 1. RT-W5-01: `if` / `verify` / `KeystreamUnique` in ProVerif / un-emitted obligation fail closed
    let if_src = r#"
level L1
protocol IfReject
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      if x == x:
        y = x
    Alice -> Bob: x
"#;
    let ast_if = parse(if_src).expect("parse if_src");
    let ir_if = lower_and_check(ast_if.clone()).ir;
    let model_if = lower_to_symbolic_model(&ast_if, &ir_if).expect("lower if_src");
    assert!(matches!(model_if.fragment, SymbolicFragment::Unsupported(_)));
    assert!(matches!(
        translate_to_tamarin(&model_if),
        Err(ModelError::UnsupportedConstruct(_))
    ));
    assert!(matches!(
        translate_to_proverif(&model_if, false),
        Err(ModelError::UnsupportedConstruct(_))
    ));
    let if_res = verify_symbolic_protocol(&ast_if, &ir_if, &default_verify_opts());
    assert_eq!(if_res.verdict, EngineVerdictKind::ModelIllformed);

    // Hand-crafted KeystreamUnique must fail closed in ProVerif
    let (g11_ast, g11_ir) = load_corpus(
        "specs/17-verified-reliability/corpus/G_literature/G11_krack_wpa2_nonce_reset.oven",
    );
    let g11_model = lower_to_symbolic_model(&g11_ast, &g11_ir).expect("lower G11");
    assert!(matches!(
        translate_to_proverif(&g11_model, false),
        Err(ModelError::UnsupportedConstruct(_))
    ));

    // Hand-crafted un-emittable Secrecy obligation must fail closed in both translators
    let mut bad_ob_model = g11_model.clone();
    bad_ob_model.obligations = vec![SecurityObligation::Secrecy {
        id: "sec_phantom_var".to_string(),
        role: "AP".to_string(),
        peer: "Supplicant".to_string(),
        var: "never_bound_secret".to_string(),
        is_session_key: false,
    }];
    assert!(matches!(
        translate_to_tamarin(&bad_ob_model),
        Err(ModelError::UnsupportedConstruct(_))
    ));
    assert!(matches!(
        translate_to_proverif(&bad_ob_model, false),
        Err(ModelError::UnsupportedConstruct(_))
    ));

    // 2. RT-W5-12: >2 party protocol must fail closed in Tamarin translator
    let three_party = r#"
level L1
protocol ThreeParty
  threat active adversary (PPT)
  parties: Alice, Bob, Charlie
:
  round 1:
    Alice:
      na <-$ Bits(128)
    Alice -> Bob: na
  round 2:
    Bob:
      nb <-$ Bits(128)
    Bob -> Charlie: nb
  round 3:
    Charlie:
      nc <-$ Bits(128)
    Charlie -> Alice: nc
"#;
    let ast_3 = parse(three_party).expect("parse 3-party");
    let ir_3 = lower_and_check(ast_3.clone()).ir;
    let model_3 = lower_to_symbolic_model(&ast_3, &ir_3).expect("lower 3-party");
    assert!(matches!(
        translate_to_tamarin(&model_3),
        Err(ModelError::UnsupportedConstruct(_))
    ));

    // 3. RT-W5-05: exact ID match, non-empty trace, kind match, cross-role collision, DiffEquiv
    let (g05_ast, g05_ir) = load_corpus(
        "specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven",
    );
    let g05_model = lower_to_symbolic_model(&g05_ast, &g05_ir).expect("lower G05");
    let (c11_ast, c11_ir) = load_corpus(
        "specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven",
    );
    let c11_model = lower_to_symbolic_model(&c11_ast, &c11_ir).expect("lower C11");

    let substr_spoof = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "sec_bob_nb_spoofed".to_string(),
        kind: WitnessKind::Secrecy {
            term: "nb".to_string(),
        },
        attacker_term: Some("~nb".to_string()),
        trace_lines: vec!["solve(!KU(~nb))".to_string()],
        raw_excerpt: "solve(!KU(~nb))".to_string(),
    };
    assert!(!replay_symbolic_attack(&c11_model, &substr_spoof).reexecuted_verified);

    let empty_trace = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "sec_bob_nb".to_string(),
        kind: WitnessKind::Secrecy {
            term: "nb".to_string(),
        },
        attacker_term: Some("~nb".to_string()),
        trace_lines: Vec::new(),
        raw_excerpt: String::new(),
    };
    assert!(!replay_symbolic_attack(&c11_model, &empty_trace).reexecuted_verified);

    let wrong_kind = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "sec_bob_nb".to_string(),
        kind: WitnessKind::Agreement {
            property: "sec_bob_nb".to_string(),
            role: "Bob".to_string(),
            term: None,
        },
        attacker_term: None,
        trace_lines: vec!["solve(!KU(~nb))".to_string()],
        raw_excerpt: "solve(!KU(~nb))".to_string(),
    };
    assert!(!replay_symbolic_attack(&c11_model, &wrong_kind).reexecuted_verified);

    // Cross-role variable-name collision: Alice leaks `s`, Bob keeps `s` under `senc`
    let cross_role = SymbolicProtocolModel {
        name: "CrossRoleCollision".to_string(),
        safe_name: "CrossRoleCollision".to_string(),
        threat: ThreatModel::MaliciousActive,
        roles: vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "s".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "out_a".to_string(),
                        msg: SymTerm::Var("s".to_string()),
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshSessionKey {
                        var: "k_bob".to_string(),
                    },
                    RoleStep::FreshNonce {
                        var: "s".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Alice".to_string(),
                        msg_var: "out_b".to_string(),
                        msg: SymTerm::Senc {
                            msg: Box::new(SymTerm::Var("s".to_string())),
                            key: Box::new(SymTerm::Var("k_bob".to_string())),
                        },
                    },
                ],
            },
        ],
        shared_keys: Vec::new(),
        session_keys: vec!["k_bob".to_string()],
        public_msgs: Vec::new(),
        obligations: vec![
            SecurityObligation::Secrecy {
                id: "sec_alice_s".to_string(),
                role: "Alice".to_string(),
                peer: "Bob".to_string(),
                var: "s".to_string(),
                is_session_key: false,
            },
            SecurityObligation::Secrecy {
                id: "sec_bob_s".to_string(),
                role: "Bob".to_string(),
                peer: "Alice".to_string(),
                var: "s".to_string(),
                is_session_key: false,
            },
        ],
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: false,
        has_senc: true,
        has_hash: false,
        has_hmac: false,
        has_sign: false,
        has_dh: false,
        has_xor: false,
        has_diff: false,
        has_pairing: false,
        has_unframed_concat: false,
        extra_functions: Vec::new(),
    };
    let w_alice = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "sec_alice_s".to_string(),
        kind: WitnessKind::Secrecy {
            term: "s".to_string(),
        },
        attacker_term: Some("~s".to_string()),
        trace_lines: vec!["solve(!KU(~s))".to_string()],
        raw_excerpt: "solve(!KU(~s))".to_string(),
    };
    let w_bob = ParsedAttackWitness {
        property: "sec_bob_s".to_string(),
        ..w_alice.clone()
    };
    assert!(replay_symbolic_attack(&cross_role, &w_alice).reexecuted_verified);
    assert!(
        !replay_symbolic_attack(&cross_role, &w_bob).reexecuted_verified,
        "Alice leaking `s` must NEVER satisfy replay for Bob's secret `s`"
    );

    // Concrete DiffEquiv distinguisher (distinguishable constants vs indistinguishable fresh nonces)
    let make_diff_model = |left: SymTerm, right: SymTerm| SymbolicProtocolModel {
        name: "DiffReplay".to_string(),
        safe_name: "DiffReplay".to_string(),
        threat: ThreatModel::MaliciousActive,
        roles: vec![ProtocolRole {
            name: "Alice".to_string(),
            safe_name: "Alice".to_string(),
            index: 0,
            peer_role: Some("Bob".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::FreshNonce {
                    var: "a".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::FreshNonce {
                    var: "b".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::Send {
                    to_role: "Bob".to_string(),
                    msg_var: "m".to_string(),
                    msg: SymTerm::Diff {
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                },
            ],
        }],
        shared_keys: Vec::new(),
        session_keys: Vec::new(),
        public_msgs: Vec::new(),
        obligations: vec![SecurityObligation::DiffEquiv {
            id: "Observational_equivalence".to_string(),
        }],
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: false,
        has_senc: false,
        has_hash: false,
        has_hmac: false,
        has_sign: false,
        has_dh: false,
        has_xor: false,
        has_diff: true,
        has_pairing: false,
        has_unframed_concat: false,
        extra_functions: Vec::new(),
    };
    let diff_witness = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "Observational_equivalence".to_string(),
        kind: WitnessKind::EquivalenceDivergence,
        attacker_term: None,
        trace_lines: vec!["diff trace".to_string()],
        raw_excerpt: "diff trace".to_string(),
    };
    let diff_bad = make_diff_model(SymTerm::Const("c_0".to_string()), SymTerm::Const("c_1".to_string()));
    assert!(
        replay_symbolic_attack(&diff_bad, &diff_witness).reexecuted_verified,
        "concrete distinguisher must separate diff(c_0, c_1)"
    );
    let diff_ok = make_diff_model(SymTerm::Var("a".to_string()), SymTerm::Var("b".to_string()));
    assert!(
        !replay_symbolic_attack(&diff_ok, &diff_witness).reexecuted_verified,
        "indistinguishable fresh nonces diff(a, b) must NOT falsely verify distinguisher"
    );

    // 4. RT-W5-05 + RT-W5-10 live checks: w2_09 Burnt+replayed, w5_04 rejects forged witness, tamarin version populated
    let (w2_09_ast, w2_09_ir) = load_corpus(
        "specs/17-verified-reliability/oracles/fixtures/w2/w2_09_proto_zero_theorems.oven",
    );
    let w2_09_res = verify_symbolic_protocol(&w2_09_ast, &w2_09_ir, &default_verify_opts());
    assert_eq!(
        w2_09_res.verdict,
        EngineVerdictKind::Burnt,
        "notes={:?} replays={:?}",
        w2_09_res.notes,
        w2_09_res.replay_verifications
    );
    assert!(w2_09_res
        .replay_verifications
        .iter()
        .any(|r| r.reexecuted_verified));

    let tam_rep = w2_09_res.tamarin_report.as_ref().expect("tamarin report");
    let tam_ver = tam_rep.version.as_deref().unwrap_or("");
    assert!(
        tam_ver.contains("1.12.0"),
        "RT-W5-10: tamarin report.version must be populated, got {:?}",
        tam_rep.version
    );

    let (w5_04_ast, w5_04_ir) = load_corpus(
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_04_r2ux08_senc_false_fire.oven",
    );
    let w5_04_model = lower_to_symbolic_model(&w5_04_ast, &w5_04_ir).expect("lower w5_04");
    let forged_w5_04 = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "sec_a_secret_msg".to_string(),
        kind: WitnessKind::Secrecy {
            term: "secret_msg".to_string(),
        },
        attacker_term: Some("~secret_msg".to_string()),
        trace_lines: vec!["forged".to_string()],
        raw_excerpt: "forged".to_string(),
    };
    assert!(
        !replay_symbolic_attack(&w5_04_model, &forged_w5_04).reexecuted_verified,
        "forged witness on CleanSymbolicSenc (w5_04) MUST fail replay!"
    );

    // Ensure forged witness on G05 also still fails replay
    let forged_g05 = ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "sec_bob_nb".to_string(),
        kind: WitnessKind::Secrecy {
            term: "nb".to_string(),
        },
        attacker_term: Some("~nb".to_string()),
        trace_lines: vec!["forged".to_string()],
        raw_excerpt: "forged".to_string(),
    };
    assert!(!replay_symbolic_attack(&g05_model, &forged_g05).reexecuted_verified);

    // Also verify RT-W5-07 via run_tamarin binary_override with fake tamarin 1.4.0
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!(
            "proofoven_tam_run_ver_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join("tamarin-prover");
        std::fs::write(&bin, "#!/bin/sh\necho 'tamarin-prover 1.4.0, (C) test'\n").unwrap();
        let mut perms = std::fs::metadata(&bin).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&bin, perms).unwrap();
        let opts = TamarinRunOptions {
            binary_override: Some(bin),
            ..Default::default()
        };
        let err = run_tamarin("theory T\nbegin\nend\n", &[], &opts).unwrap_err();
        assert!(
            matches!(err, proofoven_engines::TamarinExecError::Unavailable { .. }),
            "expected Unavailable for tamarin 1.4.0 override, got {err:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}

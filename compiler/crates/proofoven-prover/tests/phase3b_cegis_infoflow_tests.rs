use proofoven_ir::lower_and_check;
use proofoven_prover::{
    check_infoflow, synthesize_simulator, Label, SimTemplate,
};
use std::time::Instant;

fn parse_and_lower(src: &str) -> (proofoven_syntax::SourceFile, proofoven_ir::TypedIr) {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|errs| {
        panic!("parse failed: {errs:?}\nsource:\n{src}");
    });
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

// ---------------------------------------------------------------------------
// 1. Owl-Style Information-Flow Pre-Pass Tests
// ---------------------------------------------------------------------------

#[test]
fn infoflow_catches_direct_secret_leak_in_send_arrow() {
    let src = r#"
level L2
protocol LeakyProto:
  round 1:
    P: r <-$ Z_q
       y = sk
    P -> V: sk
    P -> V: y
    V: output r
"#;
    let (ast, ir) = parse_and_lower(src);
    let t0 = Instant::now();
    let report = check_infoflow(&ast, &ir);
    let elapsed = t0.elapsed();

    assert!(!report.ok, "expected secret leaks to fail infoflow check");
    assert!(
        report.findings.len() >= 3,
        "expected findings for sk, y, and r, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .all(|f| f.code == "E_INFOFLOW_SECRET_LEAK"),
        "all findings must use E_INFOFLOW_SECRET_LEAK: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.variable == "sk" && f.sink == "P -> V"),
        "expected sk leak on P -> V: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.variable == "r" && f.sink == "output"),
        "expected r leak on output: {:?}",
        report.findings
    );
    assert!(
        elapsed.as_millis() < 50,
        "infoflow pre-pass should be sub-millisecond, took {elapsed:?}"
    );
    let _ = Label::Secret;
}

#[test]
fn infoflow_accepts_hidden_group_exp_encryption_and_declassify() {
    let src = r#"
level L2
protocol SafeProto:
  round 1:
    P: r <-$ Z_q
       A = g^r
       pk = G * sk
       h = SHA256(sk)
       k <-$ Bits(128)
       ct = sk xor k
       d = declassify(nonce)
    P -> V: (A, pk, h, ct, d)
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(
        report.ok,
        "expected hidden values and declassify(nonce) to pass cleanly, got: {:?}",
        report.findings
    );
    assert!(
        report.declassified_vars.iter().any(|v| v == "nonce" || v == "d"),
        "expected declassified var to be recorded: {:?}",
        report.declassified_vars
    );
    assert!(
        report.secret_vars.iter().any(|v| v == "r"),
        "expected sampled r in secret_vars: {:?}",
        report.secret_vars
    );
}

#[test]
fn infoflow_passes_flagship_ipsica_e_and_schnorr() {
    let ipsica_src = include_str!("../../../../tests/phase01/algorithms/ipsica_e.oven");
    let (ast1, ir1) = parse_and_lower(ipsica_src);
    let rep1 = check_infoflow(&ast1, &ir1);
    assert!(
        rep1.ok,
        "flagship I_PSI_CA_E should have zero secret leaks, got: {:?}",
        rep1.findings
    );

    let schnorr_src = include_str!("../../../../tests/phase01/algorithms/schnorr_and_ot.oven");
    let (ast2, ir2) = parse_and_lower(schnorr_src);
    let rep2 = check_infoflow(&ast2, &ir2);
    assert!(
        rep2.ok,
        "flagship SchnorrID / SimpleOT should have zero secret leaks, got: {:?}",
        rep2.findings
    );
}

// ---------------------------------------------------------------------------
// 2. Template-Based CEGIS Simulator Synthesizer Tests
// ---------------------------------------------------------------------------

#[test]
fn cegis_synthesizes_extractor_ideal_simulator_for_ipsica_e() {
    let ipsica_src = include_str!("../../../../tests/phase01/algorithms/ipsica_e.oven");
    let (ast, ir) = parse_and_lower(ipsica_src);

    let results = synthesize_simulator(&ast, &ir, Some("I_PSI_CA_E"));
    assert_eq!(results.len(), 1);
    let res = &results[0];

    assert!(res.synthesized);
    assert_eq!(res.protocol, "I_PSI_CA_E");
    assert_eq!(res.functionality, "F_I_PSI_CA");
    assert_eq!(res.template, SimTemplate::ExtractorIdeal);
    assert_eq!(res.iterations, 4);
    assert!(
        res.oven_code.contains("simulator Sim_I_PSI_CA_E for I_PSI_CA_E realizing F_I_PSI_CA:"),
        "unexpected oven_code:\n{}",
        res.oven_code
    );
    assert!(
        res.oven_code.contains("ZKP.Extract")
            && res.oven_code.contains("F_I_PSI_CA.query")
            && res.oven_code.contains("HVZK.Sim"),
        "ExtractorIdeal simulator must invoke ZKP.Extract, F_I_PSI_CA.query, and HVZK.Sim:\n{}",
        res.oven_code
    );
    assert!(
        res.obligations.iter().any(|o| o.contains("KnowledgeSoundness")),
        "expected KnowledgeSoundness obligation: {:?}",
        res.obligations
    );

    // Emitted `.oven` simulator must parse cleanly with proofoven-syntax!
    let parsed = proofoven_syntax::parse(&res.oven_code);
    assert!(
        parsed.is_ok(),
        "synthesized I_PSI_CA_E simulator failed to parse: {:?}\ncode:\n{}",
        parsed.err(),
        res.oven_code
    );
}

#[test]
fn cegis_synthesizes_rewinding_zk_simulator_for_schnorr_id() {
    let schnorr_src = include_str!("../../../../tests/phase01/algorithms/schnorr_and_ot.oven");
    let (ast, ir) = parse_and_lower(schnorr_src);

    let results = synthesize_simulator(&ast, &ir, Some("SchnorrID"));
    assert_eq!(results.len(), 1);
    let res = &results[0];

    assert!(res.synthesized);
    assert_eq!(res.protocol, "SchnorrID");
    assert_eq!(res.functionality, "F_SchnorrID");
    assert_eq!(res.template, SimTemplate::RewindingZk);
    assert_eq!(res.iterations, 2);
    assert!(
        res.oven_code.contains("simulator Sim_SchnorrID for SchnorrID realizing F_SchnorrID:"),
        "unexpected oven_code:\n{}",
        res.oven_code
    );

    // Emitted `.oven` simulator must parse cleanly with proofoven-syntax!
    let parsed = proofoven_syntax::parse(&res.oven_code);
    assert!(
        parsed.is_ok(),
        "synthesized SchnorrID simulator failed to parse: {:?}\ncode:\n{}",
        parsed.err(),
        res.oven_code
    );
}

#[test]
fn cegis_synthesizes_lazy_rom_for_simple_ot_and_honest_for_semi_honest() {
    let schnorr_src = include_str!("../../../../tests/phase01/algorithms/schnorr_and_ot.oven");
    let (ast, ir) = parse_and_lower(schnorr_src);

    let ot_results = synthesize_simulator(&ast, &ir, Some("SimpleOT"));
    assert_eq!(ot_results.len(), 1);
    assert!(ot_results[0].synthesized);
    assert_eq!(ot_results[0].template, SimTemplate::LazyRomProgrammed);
    assert!(proofoven_syntax::parse(&ot_results[0].oven_code).is_ok());

    let semi_src = r#"
level L1
protocol SimplePing
  realizes F_Ping
  threat semi-honest
:
  round 1:
    A -> B: msg
"#;
    let (ast2, ir2) = parse_and_lower(semi_src);
    let semi_res = synthesize_simulator(&ast2, &ir2, None);
    assert_eq!(semi_res.len(), 1);
    assert!(semi_res[0].synthesized);
    assert_eq!(semi_res[0].template, SimTemplate::HonestTranscript);
    assert_eq!(semi_res[0].iterations, 1);
    assert!(proofoven_syntax::parse(&semi_res[0].oven_code).is_ok());
}

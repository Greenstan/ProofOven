use std::path::PathBuf;

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::{prove_ir, HopStatus, ProverConfig};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn load_repo_file(rel: &str) -> String {
    let path = repo_root().join(rel);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()))
}

fn compile_and_prove(src: &str) -> proofoven_prover::ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(
        &compiled.ir,
        &ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        },
    )
}

fn has_diag(report: &proofoven_prover::ProverReport, code: &str) -> bool {
    report.diagnostics.iter().any(|d| d.code == code)
        || report
            .theorems
            .iter()
            .any(|t| t.diagnostics.iter().any(|d| d.code == code))
}

fn hop_verified(report: &proofoven_prover::ProverReport) -> bool {
    report
        .theorems
        .iter()
        .flat_map(|t| t.hops.iter())
        .any(|h| h.status == HopStatus::Verified)
}

#[test]
fn pc01_width_mismatch_and_unknown_width_are_rejected() {
    // Known 1-bit key vs known 128-bit literal message: genuine typed mismatch -> Burnt.
    let width_rel = "specs/16-soundness-remediation/fixtures/pc01_otp_width_egg.oven";
    let report = compile_and_prove(&load_repo_file(width_rel));
    assert_ne!(report.verdict, OvenVerdict::Baked, "{width_rel} must not bake");
    assert!(
        has_diag(&report, "E_PROVER_REWRITE_FAIL")
            || has_diag(&report, "E_PROVER_UNCHECKED_TACTIC"),
        "{width_rel}: expected rewrite rejection or unchecked saturation (Opus:RT-3-4), got {:?}",
        report.diagnostics
    );
    assert!(!hop_verified(&report), "{width_rel}: OTP hop must not be verified");

    // `pc01_otp_onebit.oven` has an untyped free message symbol, so the width
    // side-condition cannot be decided: fail closed as unchecked (Underbaked), never bake.
    let onebit_rel = "specs/16-soundness-remediation/fixtures/pc01_otp_onebit.oven";
    let report = compile_and_prove(&load_repo_file(onebit_rel));
    assert_eq!(
        report.verdict,
        OvenVerdict::Underbaked,
        "{onebit_rel}: unknown message width should fail closed as Underbaked, got {:?}",
        report.diagnostics
    );
    assert!(
        has_diag(&report, "E_PROVER_UNCHECKED_TACTIC"),
        "{onebit_rel}: expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
        report.diagnostics
    );
    assert!(!hop_verified(&report), "{onebit_rel}: OTP hop must not be verified");

    // A hop that only changes the width of a uniform distribution must be rejected.
    let width_change = r#"
level L3
module WidthChange:
  game Real_Wide:
    c <-$ Bits(128)
    return c
  game Ideal_Narrow:
    c <-$ Bits(256)
    return c
  theorem wrong_width
    threat chosen-plaintext adversary (PPT)
    claim: Real_Wide === Ideal_Narrow
    bound: 0
  proof:
    Real_Wide ~> Ideal_Narrow by egg | loss: 0
"#;
    let rep = compile_and_prove(width_change);
    assert_ne!(rep.verdict, OvenVerdict::Baked);
    assert!(
        has_diag(&rep, "E_PROVER_REWRITE_FAIL")
            || has_diag(&rep, "E_PROVER_UNCHECKED_TACTIC"),
        "width-changing hop diagnostics (Opus:RT-3-4: unproved saturation is Underbaked): {:?}",
        rep.diagnostics
    );
    assert!(!hop_verified(&rep));

    // Raw untyped `U` distribution has unknown width and must fail closed.
    let unknown_width = r#"
level L3
module UnknownWidth:
  game Real_Weak:
    k <-$ U
    m <-$ Bits(128)
    c = k xor m
    return c
  game Ideal_Uniform:
    c <-$ U
    return c
  theorem unknown_width_is_rejected
    threat chosen-plaintext adversary (PPT)
    claim: Real_Weak === Ideal_Uniform
    bound: 0
  proof:
    Real_Weak ~> Ideal_Uniform by egg | loss: 0
"#;
    let rep = compile_and_prove(unknown_width);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Underbaked,
        "unknown-width diagnostics: {:?}",
        rep.diagnostics
    );
    assert!(
        has_diag(&rep, "E_PROVER_UNCHECKED_TACTIC")
            && !has_diag(&rep, "E_PROVER_REWRITE_FAIL"),
        "unknown-width diagnostics: {:?}",
        rep.diagnostics
    );
    assert!(!hop_verified(&rep));
}

#[test]
fn pc01_equal_width_otp_still_verifies() {
    let literal = r#"
level L3
module OTP_Width(secparam lambda = 128):
  game Real_Weak:
    m = 0xdeadbeefdeadbeefdeadbeefdeadbeef:128
    k <-$ Bits(128)
    c = k xor m
    return c
  game Ideal_Uniform:
    c <-$ Bits(128)
    return c
  theorem equal_key_is_perfect
    threat chosen-plaintext adversary (PPT)
    claim: Real_Weak === Ideal_Uniform
    bound: 0
  proof:
    Real_Weak ~> Ideal_Uniform by egg | loss: 0
"#;
    let rep = compile_and_prove(literal);
    assert_eq!(rep.verdict, OvenVerdict::Baked, "literal: {:?}", rep.diagnostics);
    assert!(rep.theorems[0].hops[0].proof_trace.is_some());

    let sampled = r#"
level L3
module OTP_Width(secparam lambda = 128):
  game Real_Weak:
    m <-$ Bits(128)
    k <-$ Bits(128)
    c = k xor m
    return c
  game Ideal_Uniform:
    c <-$ Bits(128)
    return c
  theorem equal_key_is_perfect
    threat chosen-plaintext adversary (PPT)
    claim: Real_Weak === Ideal_Uniform
    bound: 0
  proof:
    Real_Weak ~> Ideal_Uniform by egg | loss: 0
"#;
    let rep = compile_and_prove(sampled);
    assert_eq!(rep.verdict, OvenVerdict::Baked, "sampled: {:?}", rep.diagnostics);
    assert!(rep.theorems[0].hops[0].proof_trace.is_some());

    // A wider key (256-bit key masking a 128-bit message) is still one-time-pad sound.
    let wider = r#"
level L3
module OTP_Wider(secparam lambda = 128):
  game Real_Weak:
    m <-$ Bits(128)
    k <-$ Bits(256)
    c = k xor m
    return c
  game Ideal_Uniform:
    c <-$ Bits(256)
    return c
  theorem wider_key_is_perfect
    threat chosen-plaintext adversary (PPT)
    claim: Real_Weak === Ideal_Uniform
    bound: 0
  proof:
    Real_Weak ~> Ideal_Uniform by egg | loss: 0
"#;
    let rep = compile_and_prove(wider);
    assert_eq!(rep.verdict, OvenVerdict::Baked, "wider: {:?}", rep.diagnostics);
    assert!(rep.theorems[0].hops[0].proof_trace.is_some());
}

#[test]
fn pc01_mf04_otp_without_pad_hop_not_verified() {
    // Spec 15 MF-04 shape with the simulator declared: the protocol samples a pad but
    // sends `ct = msg` (pad removed), so the OTP/mask hint side-condition must fail.
    let src = load_repo_file(
        "specs/15-semantic-core-and-security-notions/fixtures/must_fail/mf04_otp_without_pad.oven",
    );
    assert!(src.contains("simulator Sim_OTP"));
    let report = compile_and_prove(&src);
    assert_ne!(report.verdict, OvenVerdict::Baked);
    assert_eq!(report.verdict, OvenVerdict::Underbaked);
    assert!(
        has_diag(&report, "E_PROVER_UNCHECKED_TACTIC"),
        "mf04 diagnostics: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .theorems
            .iter()
            .flat_map(|t| t.hops.iter())
            .any(|h| h.to_game.contains("Ideal(Sim_OTP)") && h.status == HopStatus::Verified),
        "mf04 OTP hop must not be verified: {:?}",
        report.theorems[0].hops
    );
    assert!(
        report.theorems[0]
            .diagnostics
            .iter()
            .any(|d| d.message.contains("OTP/mask rewrite hint side-condition failed")),
        "expected OTP side-condition failure diagnostic: {:?}",
        report.theorems[0].diagnostics
    );
}

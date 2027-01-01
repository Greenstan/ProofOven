//! Phase 9 Live Lean 4 <-> Pure-Rust `proofoven-certcheck` Differential Tests
//! for Zero-TCB `ReductionEndpointTrace` (`realEndpointTrace` / `idealEndpointTrace`).

use proofoven_certcheck::{
    CryptoBinOp, CryptoExpr, CryptoExprStep, ExprPath, HopEvidence, HopProof, NonNegRat,
    ProofCertificateV1, RatBound, ReductionEndpointTrace, ReductionEvidence, RewriteDir,
    RigorLevel, VerifiedSourceBinding,
};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_lean_bridge::{
    emit_certcheck_v1, emit_lean_certificate, emit_lean_from_cert_v1,
    verify_with_certcheck_and_lean_bound, verify_with_lean,
};
use proofoven_prover::{prove_ir, ProverConfig};
use std::path::PathBuf;

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn lean_root() -> PathBuf {
    repo_root().join("lean")
}

fn rat(n: u64, d: u64) -> NonNegRat {
    NonNegRat::from_u64_ratio(n, d).unwrap()
}

fn bound_term(key: &str, n: u64, d: u64) -> RatBound {
    RatBound::of_term(key, rat(n, d))
}

fn sample_valid_rewrite_trace() -> ReductionEndpointTrace {
    let lhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("a".into())),
            Box::new(CryptoExpr::Var("b".into())),
        )),
    );
    let rhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("b".into())),
            Box::new(CryptoExpr::Var("a".into())),
        )),
    );
    ReductionEndpointTrace {
        lhs,
        rhs,
        steps: vec![CryptoExprStep {
            rule_id: "rw_add_comm".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::bin_r(ExprPath::Here),
        }],
    }
}

fn sample_valid_refl_trace() -> ReductionEndpointTrace {
    let expr = CryptoExpr::BinOp(
        CryptoBinOp::Gmul,
        Box::new(CryptoExpr::Var("m".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::Gexp,
            Box::new(CryptoExpr::Var("g".into())),
            Box::new(CryptoExpr::Var("c".into())),
        )),
    );
    ReductionEndpointTrace {
        lhs: expr.clone(),
        rhs: expr,
        steps: Vec::new(),
    }
}

fn build_reduction_cert(
    name: &str,
    real_trace: Option<ReductionEndpointTrace>,
    ideal_trace: Option<ReductionEndpointTrace>,
) -> ProofCertificateV1 {
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: format!("Proto_{name}"),
        theorem_name: format!("thm_{name}"),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "Real_G".into(),
        claim_end: "Ideal_G".into(),
        declared_assumptions: vec!["DDH(G)".into()],
        claimed_bound: bound_term("Adv(DDH(G))", 1, 1),
        hops: vec![HopProof {
            from_game: "Real_G".into(),
            to_game: "Ideal_G".into(),
            loss: bound_term("Adv(DDH(G))", 1, 1),
            evidence: HopEvidence::Reduction(ReductionEvidence {
                assumption_name: "DDH(G)".into(),
                adversary_name: "B_DDH_G".into(),
                advantage_factor: rat(1, 1),
                reduction_loss_term: bound_term("Adv(DDH(G))", 1, 1),
                real_endpoint_trace: real_trace,
                ideal_endpoint_trace: ideal_trace,
            }),
        }],
        axioms: vec![
            "propext".into(),
            "Classical.choice".into(),
            "Quot.sound".into(),
        ],
        lrat_proofs: Vec::new(),
    };
    cert.seal_pure_digest();
    cert
}

#[test]
fn reduction_endpoint_traces_valid_accepted_by_both_kernels() {
    let cert = build_reduction_cert(
        "red_ep_valid",
        Some(sample_valid_rewrite_trace()),
        Some(sample_valid_refl_trace()),
    );

    let lean_src = emit_lean_from_cert_v1(&cert);
    assert!(
        lean_src.contains("realEndpointTrace := some"),
        "expected `realEndpointTrace := some` in Lean cert:\n{lean_src}"
    );
    assert!(
        lean_src.contains("idealEndpointTrace := some"),
        "expected `idealEndpointTrace := some` in Lean cert:\n{lean_src}"
    );

    let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3)
        .expect("VALID_BLAKE3 must be a valid 64-hex digest");
    let diff = verify_with_certcheck_and_lean_bound(&cert, &lean_root(), Some(&binding))
        .expect("differential check must execute");
    assert!(
        diff.agreed && diff.rust_ok && diff.lean_ok,
        "expected BOTH kernels to ACCEPT valid reduction endpoint traces: {diff:?}"
    );
}

#[test]
fn reduction_endpoint_trace_tampered_real_rejected_by_both_kernels() {
    let mut bad_real = sample_valid_rewrite_trace();
    bad_real.rhs = CryptoExpr::Var("forged_real_rhs".into());

    let cert = build_reduction_cert(
        "red_ep_tamper_real",
        Some(bad_real),
        Some(sample_valid_refl_trace()),
    );
    let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3)
        .expect("VALID_BLAKE3 must be a valid 64-hex digest");
    let diff = verify_with_certcheck_and_lean_bound(&cert, &lean_root(), Some(&binding))
        .expect("differential check must execute");
    assert!(
        diff.agreed && !diff.rust_ok && !diff.lean_ok,
        "expected BOTH kernels to REJECT tampered real_endpoint_trace: {diff:?}"
    );
}

#[test]
fn reduction_endpoint_trace_tampered_ideal_rejected_by_both_kernels() {
    let mut bad_ideal = sample_valid_refl_trace();
    bad_ideal.rhs = CryptoExpr::Var("forged_ideal_rhs".into());

    let cert = build_reduction_cert(
        "red_ep_tamper_ideal",
        Some(sample_valid_rewrite_trace()),
        Some(bad_ideal),
    );
    let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3)
        .expect("VALID_BLAKE3 must be a valid 64-hex digest");
    let diff = verify_with_certcheck_and_lean_bound(&cert, &lean_root(), Some(&binding))
        .expect("differential check must execute");
    assert!(
        diff.agreed && !diff.rust_ok && !diff.lean_ok,
        "expected BOTH kernels to REJECT tampered ideal_endpoint_trace: {diff:?}"
    );
}

#[test]
fn reduction_endpoint_trace_half_verified_rejected_by_both_kernels() {
    // 1. Some(real) + None(ideal) MUST be rejected by BOTH kernels.
    let cert_real_only = build_reduction_cert(
        "red_ep_half_real_only",
        Some(sample_valid_rewrite_trace()),
        None,
    );
    let binding = VerifiedSourceBinding::attest_verified_source(&cert_real_only.typed_ir_blake3)
        .expect("VALID_BLAKE3 must be a valid 64-hex digest");
    let diff_ro =
        verify_with_certcheck_and_lean_bound(&cert_real_only, &lean_root(), Some(&binding))
            .expect("differential check must execute");
    assert!(
        diff_ro.agreed && !diff_ro.rust_ok && !diff_ro.lean_ok,
        "expected BOTH kernels to REJECT half-verified (Some, None) reduction: {diff_ro:?}"
    );

    // 2. None(real) + Some(ideal) MUST be rejected by BOTH kernels.
    let cert_ideal_only = build_reduction_cert(
        "red_ep_half_ideal_only",
        None,
        Some(sample_valid_refl_trace()),
    );
    let diff_io =
        verify_with_certcheck_and_lean_bound(&cert_ideal_only, &lean_root(), Some(&binding))
            .expect("differential check must execute");
    assert!(
        diff_io.agreed && !diff_io.rust_ok && !diff_io.lean_ok,
        "expected BOTH kernels to REJECT half-verified (None, Some) reduction: {diff_io:?}"
    );
}

#[test]
fn phase09_verified_reduction_fixtures_dual_certify_with_endpoint_traces() {
    let fixtures = [
        "tests/phase09/elgamal_ddh_verified_reduction.oven",
        "tests/phase09/prf_ind_cpa_verified_reduction.oven",
    ];
    for rel in fixtures {
        let path = repo_root().join(rel);
        let src = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let ast = proofoven_syntax::parse(&src)
            .unwrap_or_else(|e| panic!("parse failed for {rel}: {e:?}"));
        let compiled = lower_and_check(ast);
        let cfg = ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        };
        let report = prove_ir(&compiled.ir, &cfg);
        assert_eq!(
            report.verdict,
            OvenVerdict::Baked,
            "{rel} should prove to Baked: {:?}",
            report.diagnostics
        );

        let certs = emit_certcheck_v1(&compiled.ir, &report, true);
        assert_eq!(certs.len(), 1, "{rel}: expected 1 certificate");
        let cert = &certs[0];
        let red_ev = cert.hops.iter().find_map(|h| match &h.evidence {
            HopEvidence::Reduction(ev) => Some(ev),
            _ => None,
        });
        let red_ev = red_ev.unwrap_or_else(|| panic!("{rel}: expected ReductionEvidence hop"));
        assert!(
            red_ev.real_endpoint_trace.is_some() && red_ev.ideal_endpoint_trace.is_some(),
            "{rel}: expected BOTH real_endpoint_trace and ideal_endpoint_trace in ProofCertificateV1"
        );
        assert!(
            red_ev.is_verified_reduction(),
            "{rel}: ReductionEvidence::is_verified_reduction() must be true"
        );

        // 1. Differential parity check (proofoven-certcheck + live Lean 4)
        let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3)
            .unwrap_or_else(|e| panic!("{rel}: invalid typed_ir_blake3: {e:?}"));
        let diff = verify_with_certcheck_and_lean_bound(cert, &lean_root(), Some(&binding))
            .unwrap_or_else(|e| panic!("{rel}: differential verify failed: {e}"));
        assert!(
            diff.agreed && diff.rust_ok && diff.lean_ok,
            "{rel}: differential check failed: {diff:?}"
        );

        // 2. Direct `emit_lean_certificate` + live Lean 4 check
        let lean_src = emit_lean_certificate(&compiled.ir, &report);
        assert!(
            lean_src.contains("realEndpointTrace := some")
                && lean_src.contains("idealEndpointTrace := some"),
            "{rel}: expected endpoint traces in emit_lean_certificate output:\n{lean_src}"
        );
        let lean_res = verify_with_lean(&compiled.ir, &report, &lean_root())
            .unwrap_or_else(|e| panic!("{rel}: verify_with_lean failed: {e}"));
        assert!(
            lean_res.verified && lean_res.axiom_audit_clean,
            "{rel}: live Lean 4 rejected emit_lean_certificate output: {}",
            lean_res.stderr
        );
    }
}

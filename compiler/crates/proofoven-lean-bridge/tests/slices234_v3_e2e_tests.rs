//! Spec 15 Slices 2, 3, and 4 End-to-End Tests:
//! - Slice 2 (`CoreV3Mac` / Gate G-S2): Honest PRF-MAC EUF-CMA + 4 `.oven` mutants
//! - Slice 3 (`CoreV3Sim` / Gate G-S3): Honest OTP (`F_SMT`) + Honest Shamir 2-of-3 (`F_SecretShare`) + 4 `.oven` mutants
//! - Slice 4 (`CoreV3Hybrid` / Gate G-S4): Honest `HybridPKE(K: KEM, D: SymEnc)` + 4 `.oven` mutants
//!
//! Every honest fixture is lowered from `.oven` -> `CoreV3*`, verified by Rust `proofoven-certcheck`,
//! round-tripped through strict JSON (`V3AnyCert::from_json_str`), and certified live in Lean 4
//! (`lake env lean`) under the strict axiom whitelist `["propext", "Quot.sound"]` in `< 5s`.
//! Every mutant MUST be rejected by BOTH Rust `proofoven-certcheck` AND the live Lean 4 kernel!

use proofoven_ir::lower_and_check;
use proofoven_lean_bridge::{
    certify_any_v3_with_lean, synthesize_any_v3_for_theorem, theorem_targets_v3, V3AnyCert,
    V3_ALLOWED_AXIOMS,
};
use proofoven_prover::{prove_ir, ProverConfig};
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn lean_root() -> PathBuf {
    repo_root().join("lean")
}

fn load_fixture(rel: &str) -> String {
    let p = repo_root().join(rel);
    std::fs::read_to_string(&p)
        .unwrap_or_else(|e| panic!("failed to read fixture {}: {e}", p.display()))
}

fn compile_and_prove(label: &str, src: &str) -> (proofoven_ir::TypedIr, proofoven_prover::ProverReport) {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert!(
        !report.theorems.is_empty(),
        "{label}: expected at least 1 theorem in prover report"
    );
    (compiled.ir, report)
}

fn assert_honest_v3_passes_rust_and_lean(label: &str, src: &str, expected_kind: &str) {
    let (ir, report) = compile_and_prove(label, src);
    let thm = &report.theorems[0];
    assert!(
        theorem_targets_v3(thm),
        "{label}: expected theorem_targets_v3 = true (scheme_notion_claim={:?}, sim_claim={:?}, diags={:?})",
        thm.scheme_notion_claim,
        thm.sim_claim,
        thm.diagnostics
    );

    let outcome = synthesize_any_v3_for_theorem(&ir, thm);
    assert!(
        outcome.rust_accepted,
        "{label}: expected Rust V3 certcheck acceptance, got failure: {:?} (cex={:?})",
        outcome.failure_reason,
        outcome.counterexample_summary
    );
    let cert = outcome
        .certificate
        .as_ref()
        .unwrap_or_else(|| panic!("{label}: expected Some(V3AnyCert)"));
    assert_eq!(cert.kind_label(), expected_kind);
    assert!(!cert.core_blake3().is_empty());
    assert!(outcome.proved_statement.is_some());

    // Strict JSON roundtrip via V3AnyCert::from_json_str
    let json = cert
        .to_json_pretty()
        .unwrap_or_else(|e| panic!("{label}: to_json_pretty failed: {e}"));
    let reparsed = V3AnyCert::from_json_str(&json)
        .unwrap_or_else(|e| panic!("{label}: from_json_str failed: {e}"));
    assert_eq!(reparsed.kind_label(), expected_kind);
    assert_eq!(reparsed.core_blake3(), cert.core_blake3());

    // Live Lean 4 certification
    let root = lean_root();
    let lean_res = certify_any_v3_with_lean(cert, Some(&root));
    eprintln!(
        "[{label}] live Lean 4 V3 ({expected_kind}): accepted={}, elapsed={}ms, axioms={:?}",
        lean_res.accepted, lean_res.elapsed_ms, lean_res.axioms
    );
    assert!(
        lean_res.accepted,
        "{label}: live Lean 4 certification failed!\nerror: {:?}\nstderr:\n{}\nstdout:\n{}\nsource:\n{}",
        lean_res.error,
        lean_res.stderr,
        lean_res.stdout,
        lean_res.lean_source
    );
    assert!(
        lean_res.forbidden_axioms.is_empty(),
        "{label}: forbidden axioms detected: {:?}",
        lean_res.forbidden_axioms
    );
    for ax in &lean_res.axioms {
        assert!(
            V3_ALLOWED_AXIOMS.contains(&ax.as_str()),
            "{label}: unexpected axiom `{ax}` outside {:?}",
            V3_ALLOWED_AXIOMS
        );
    }
    assert!(
        lean_res.elapsed_ms < 5_000,
        "{label}: live Lean 4 certification took {} ms (budget < 5000 ms)",
        lean_res.elapsed_ms
    );
}

fn assert_mutant_v3_rejected_by_rust_and_lean(label: &str, src: &str, expected_kind: &str) {
    let (ir, report) = compile_and_prove(label, src);
    let thm = &report.theorems[0];
    let outcome = synthesize_any_v3_for_theorem(&ir, thm);
    assert!(
        !outcome.rust_accepted,
        "{label}: MUTANT WAS WRONGLY ACCEPTED BY RUST CERTCHECK! cert={:?}",
        outcome.certificate
    );
    assert!(
        outcome.failure_reason.is_some(),
        "{label}: expected descriptive failure_reason"
    );
    assert!(
        outcome.counterexample_summary.is_some(),
        "{label}: expected counterexample_summary on rejection"
    );

    let cert = outcome
        .certificate
        .as_ref()
        .unwrap_or_else(|| panic!("{label}: expected lowered mutant cert for Lean 4 rejection check"));
    assert_eq!(cert.kind_label(), expected_kind);

    // Strict JSON parser must ALSO reject the mutant cert
    let json = cert.to_json_pretty().expect("serialize mutant cert");
    assert!(
        V3AnyCert::from_json_str(&json).is_err(),
        "{label}: V3AnyCert::from_json_str MUST reject mutant certificate!"
    );

    // Live Lean 4 kernel MUST ALSO reject the lowered mutant cert
    let root = lean_root();
    let lean_res = certify_any_v3_with_lean(cert, Some(&root));
    eprintln!(
        "[{label}] mutant live Lean 4 ({expected_kind}): accepted={}, elapsed={}ms, rust_err={:?}",
        lean_res.accepted, lean_res.elapsed_ms, outcome.failure_reason
    );
    assert!(
        !lean_res.accepted,
        "{label}: MUTANT WAS WRONGLY ACCEPTED BY LIVE LEAN 4 KERNEL!\nsource:\n{}",
        lean_res.lean_source
    );
}

// ============================================================================
// 1. Slice 2 (Gate G-S2): PRF-MAC EUF-CMA + 4 Mutants
// ============================================================================

#[test]
fn slice2_prf_mac_euf_cma_honest_and_four_mutants() {
    let honest = load_fixture("tests/phase11_slices234/prf_mac_euf_cma_v3.oven");
    assert_honest_v3_passes_rust_and_lean("Slice2_Honest_PrfMac", &honest, "euf_cma");

    // Mutant 2a: Constant tag `return 0`
    let mut_const_tag = honest.replace("return F(k, m)", "return 0");
    assert_ne!(mut_const_tag, honest);
    assert_mutant_v3_rejected_by_rust_and_lean("Slice2_Mut2a_ConstTag", &mut_const_tag, "euf_cma");

    // Mutant 2b: Tag leaks secret key `return (F(k, m), k)`
    let mut_leak_key = honest.replace("return F(k, m)", "return (F(k, m), k)");
    assert_ne!(mut_leak_key, honest);
    assert_mutant_v3_rejected_by_rust_and_lean("Slice2_Mut2b_LeakKey", &mut_leak_key, "euf_cma");

    // Mutant 2c: Reduction omits freshness guard `not (m in Q)`
    let mut_no_fresh = honest.replace("return t == f(m) and not (m in Q)", "return t == f(m)");
    assert_ne!(mut_no_fresh, honest);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice2_Mut2c_NoFreshGuard",
        &mut_no_fresh,
        "euf_cma",
    );

    // Mutant 2d: Wrong guessing bound `1 / 2^128` when `q_V = 16`
    let mut_wrong_bound = honest.replace(
        "bound: Adv(PRF(F)) + q_V / 2^128",
        "bound: Adv(PRF(F)) + 1 / 2^128",
    );
    assert_ne!(mut_wrong_bound, honest);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice2_Mut2d_WrongBound",
        &mut_wrong_bound,
        "euf_cma",
    );
}

// ============================================================================
// 2. Slice 3 (Gate G-S3): OTP (F_SMT) + Shamir 2-of-3 (F_SecretShare) + 4 Mutants
// ============================================================================

#[test]
fn slice3_simulation_otp_shamir_honest_and_four_mutants() {
    let honest_otp = load_fixture("tests/phase11_slices234/otp_f_smt_sim_v3.oven");
    assert_honest_v3_passes_rust_and_lean("Slice3a_Honest_OTP", &honest_otp, "simulation");

    let honest_shamir = load_fixture("tests/phase11_slices234/shamir_2of3_sim_v3.oven");
    assert_honest_v3_passes_rust_and_lean("Slice3b_Honest_Shamir", &honest_shamir, "simulation");

    // Mutant 3a (mf04): OTP with pad removed (`ct = msg`)
    let mut_no_pad = honest_otp.replace("ct = (msg + pad) % 257", "ct = msg");
    assert_ne!(mut_no_pad, honest_otp);
    assert_mutant_v3_rejected_by_rust_and_lean("Slice3_Mut3a_OtpNoPad", &mut_no_pad, "simulation");

    // Mutant 3b (mf05): Shamir missing `case corrupt(P3)`
    let mut_missing_case = honest_shamir.replace(
        "    case corrupt(P3) using Sim_Shamir:\n      by stat_tvd (shamir_linear_mask)",
        "",
    );
    assert_ne!(mut_missing_case, honest_shamir);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice3_Mut3b_MissingCaseP3",
        &mut_missing_case,
        "simulation",
    );

    // Mutant 3c: Simulator reads honest input `msg`
    let mut_sim_honest = honest_otp.replace(
        "output (msg_len, sim_ct)",
        "output (msg_len, msg)",
    );
    assert_ne!(mut_sim_honest, honest_otp);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice3_Mut3c_SimReadsHonestMsg",
        &mut_sim_honest,
        "simulation",
    );

    // Mutant 3d: Simulator reads undeclared leakage `extra_leak`
    let mut_undeclared_leak = honest_otp.replace(
        "output (msg_len, sim_ct)",
        "output (extra_leak, sim_ct)",
    );
    assert_ne!(mut_undeclared_leak, honest_otp);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice3_Mut3d_UndeclaredLeakage",
        &mut_undeclared_leak,
        "simulation",
    );
}

// ============================================================================
// 3. Slice 4 (Gate G-S4): Generic Functor HybridPKE(K: KEM, D: SymEnc) + 4 Mutants
// ============================================================================

#[test]
fn slice4_hybrid_pke_kem_dem_honest_and_four_mutants() {
    let honest = load_fixture("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven");
    assert_honest_v3_passes_rust_and_lean("Slice4_Honest_HybridPKE", &honest, "hybrid_kem_dem");

    // Mutant 4a: Constant DEM key `D.encrypt(0, m)`
    let mut_const_key = honest.replace("c_dem <- D.encrypt(ss, m)", "c_dem <- D.encrypt(0, m)");
    assert_ne!(mut_const_key, honest);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice4_Mut4a_ConstDemKey",
        &mut_const_key,
        "hybrid_kem_dem",
    );

    // Mutant 4b: Plaintext in clear `return (c_kem, m)`
    let mut_plaintext = honest.replace("return (c_kem, c_dem)", "return (c_kem, m)");
    assert_ne!(mut_plaintext, honest);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice4_Mut4b_PlaintextInClear",
        &mut_plaintext,
        "hybrid_kem_dem",
    );

    // Mutant 4c: Missing KEM assumption (`assuming OT_IND(D)` only)
    let mut_no_kem_assump = honest.replace(
        "assuming IND_CPA(K), OT_IND(D)",
        "assuming OT_IND(D)",
    );
    assert_ne!(mut_no_kem_assump, honest);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice4_Mut4c_MissingKemAssump",
        &mut_no_kem_assump,
        "hybrid_kem_dem",
    );

    // Mutant 4d: Missing DEM term in bound (`bound: Adv(IND_CPA(K))` only)
    let mut_no_dem_bound = honest.replace(
        "bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))",
        "bound: Adv(IND_CPA(K))",
    );
    assert_ne!(mut_no_dem_bound, honest);
    assert_mutant_v3_rejected_by_rust_and_lean(
        "Slice4_Mut4d_MissingDemBound",
        &mut_no_dem_bound,
        "hybrid_kem_dem",
    );
}

//! Wave 5 / Phase 11 Step 4 estimator regressions:
//! resolved assumption arguments, exact-ID estimation (no substring heuristics),
//! user-defined primitive warnings, keyspace caps, and honest conditional estimates.

use std::path::PathBuf;

use proofoven_ir::{lower_and_check, OvenVerdict, Severity};
use proofoven_prover::{
    estimate_symmetric, estimate_theorem, parse_bound_str, prove_ir, ProverConfig, ProverReport,
    RefineProfile,
};

fn fixture(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/wave5_estimator")
        .join(name);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read fixture {}: {e}", path.display()))
}

fn compile_and_prove(src: &str, cfg: &ProverConfig) -> ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(&compiled.ir, cfg)
}

fn all_diags(rep: &ProverReport) -> Vec<&proofoven_ir::DiagnosticEnvelope> {
    let mut out: Vec<_> = rep.diagnostics.iter().collect();
    for t in &rep.theorems {
        for d in &t.diagnostics {
            out.push(d);
        }
    }
    out
}

#[test]
fn estimate_symmetric_uses_exact_ids_not_substrings() {
    // Contains "des" inside "CodesignAES" — must NOT be DES.
    let (c, _, _) = estimate_symmetric("CodesignAES", Some(128.0));
    assert_eq!(c, 128.0, "CodesignAES must not be downgraded to DES/56b");
    // Contains "aes256" but is not a catalogued primitive.
    let (c, _, label) = estimate_symmetric("Totally_Secure_AES256_Trust_Me", Some(128.0));
    assert_eq!(c, 128.0, "unknown name must fall back to generic lambda, not AES-256");
    assert_eq!(label, "GenericSymmetric/Grover");
    // Exact IDs / aliases still map to catalogued bits.
    assert_eq!(estimate_symmetric("DES", None).0, 56.0);
    assert_eq!(estimate_symmetric("3DES", None).0, 32.0);
    assert_eq!(estimate_symmetric("AES-128", None).0, 128.0);
    assert_eq!(estimate_symmetric("AES-256", None).0, 256.0);
}

#[test]
fn codesign_aes_wrapper_is_not_downgraded_to_des() {
    let src = fixture("codesign_aes.oven");
    let rep = compile_and_prove(&src, &ProverConfig::default());
    let thm = &rep.theorems[0];
    let est = thm.complexity.as_ref().expect("complexity estimate");
    assert_eq!(est.components.len(), 1);
    assert_eq!(est.components[0].direct_classical_bits, 128.0);
    assert_ne!(est.components[0].estimator, "ExhaustiveSearch(DES)");
    assert_ne!(est.components[0].direct_classical_bits, 56.0);
    // User-defined wrapper still carries the warning + conditional marker.
    let diags = all_diags(&rep);
    assert!(
        diags
            .iter()
            .any(|d| d.code == "W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE"),
        "expected W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE: {diags:?}"
    );
    assert!(
        est.conditional_on.iter().any(|c| c.contains("CodesignAES")),
        "expected conditional marker for CodesignAES, got {:?}",
        est.conditional_on
    );
}

#[test]
fn my_aes128_and_trust_me_are_generic_conditional_and_warned() {
    for (file, prim) in [
        ("my_aes128.oven", "MyAES128"),
        ("totally_secure_aes256.oven", "Totally_Secure_AES256_Trust_Me"),
    ] {
        let src = fixture(file);
        let rep = compile_and_prove(&src, &ProverConfig::default());
        let thm = &rep.theorems[0];
        let est = thm.complexity.as_ref().expect("complexity estimate");
        let comp = &est.components[0];
        assert_eq!(comp.estimator, "GenericSymmetric/Grover", "{file}");
        assert_ne!(comp.direct_classical_bits, 256.0, "{file} must not be AES-256");
        assert!(
            comp.conditional_on.iter().any(|c| c.contains(prim)),
            "{file}: expected conditional marker on {prim}, got {:?}",
            comp.conditional_on
        );
        assert!(
            est.conditional_on.iter().any(|c| c.contains(prim)),
            "{file}: expected overall conditional marker on {prim}, got {:?}",
            est.conditional_on
        );
        let diags = all_diags(&rep);
        let warn = diags
            .iter()
            .find(|d| d.code == "W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE")
            .unwrap_or_else(|| panic!("{file}: expected user-defined warning, got {diags:?}"));
        assert_eq!(warn.severity, Severity::Warning);
    }
}

#[test]
fn renamed_des_wrapper_inherits_broken_des_rating() {
    let src = fixture("renamed_des.oven");
    let rep = compile_and_prove(&src, &ProverConfig::default());
    let thm = &rep.theorems[0];
    let est = thm.complexity.as_ref().expect("complexity estimate");
    let comp = &est.components[0];
    assert_eq!(comp.direct_classical_bits, 56.0);
    assert_eq!(comp.direct_quantum_bits, Some(28.0));
    assert_eq!(comp.estimator, "ExhaustiveSearch(DES)");
    let diags = all_diags(&rep);
    assert!(
        diags
            .iter()
            .any(|d| d.code == "W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE"),
        "expected user-defined warning: {diags:?}"
    );
}

#[test]
fn unknown_assumption_argument_emits_error_and_fails_closed() {
    let src = fixture("does_not_exist.oven");
    let rep = compile_and_prove(&src, &ProverConfig::default());
    let diags = all_diags(&rep);
    let err = diags
        .iter()
        .find(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION_ARG")
        .unwrap_or_else(|| panic!("expected E_PROVER_UNKNOWN_ASSUMPTION_ARG: {diags:?}"));
    assert_eq!(err.severity, Severity::Error);
    assert_eq!(err.verdict_impact, OvenVerdict::Underbaked);
    assert!(err.message.contains("DoesNotExist"), "{}", err.message);
    assert_eq!(rep.verdict, OvenVerdict::Underbaked);
    let est = rep.theorems[0].complexity.as_ref().expect("estimate");
    assert_eq!(est.components[0].direct_classical_bits, 0.0);
}

#[test]
fn aes128_with_bits16_key_is_capped_at_16_classical_and_8_quantum() {
    let src = fixture("aes128_bits16.oven");
    let rep = compile_and_prove(&src, &ProverConfig::default());
    let thm = &rep.theorems[0];
    let est = thm.complexity.as_ref().expect("estimate");
    assert_eq!(est.components[0].direct_classical_bits, 16.0);
    assert_eq!(est.components[0].direct_quantum_bits, Some(8.0));
    assert_eq!(est.overall_provable_bits, 16.0);
    assert!(
        thm.diagnostics
            .iter()
            .any(|d| d.code == "E_COMPLEX_BELOW_TARGET"),
        "expected E_COMPLEX_BELOW_TARGET: {:?}",
        thm.diagnostics
    );
    assert_eq!(thm.verdict, OvenVerdict::BurntWeak);

    let qcfg = ProverConfig {
        quantum: true,
        ..ProverConfig::default()
    };
    let qrep = compile_and_prove(&src, &qcfg);
    let qest = qrep.theorems[0].complexity.as_ref().expect("quantum estimate");
    assert!(qest.quantum_mode);
    assert_eq!(qest.overall_provable_bits, 8.0);
    assert_eq!(qrep.theorems[0].verdict, OvenVerdict::BurntWeak);
}

#[test]
fn aes128_with_byte16_or_bits128_key_remains_128_bits() {
    for file in ["aes128_byte16.oven", "aes128_bits128.oven"] {
        let src = fixture(file);
        let rep = compile_and_prove(&src, &ProverConfig::default());
        let thm = &rep.theorems[0];
        let est = thm.complexity.as_ref().expect("estimate");
        assert_eq!(est.components[0].direct_classical_bits, 128.0, "{file}");
        assert_eq!(est.components[0].direct_quantum_bits, Some(64.0), "{file}");
        assert_eq!(est.overall_provable_bits, 128.0, "{file}");
        assert!(
            !thm.diagnostics
                .iter()
                .any(|d| d.code == "E_COMPLEX_BELOW_TARGET"),
            "{file} must not be below target: {:?}",
            thm.diagnostics
        );
    }
}

#[test]
fn scheme_claim_keyspace_caps_prp_aes128_to_bits16_key_type() {
    let src = r#"
level L2
import std.assump.PRP
import std.notions.PRP
import std.crypto.AES128

module ClaimKeyDemo(secparam lambda = 128):
  @no_auto_test
  scheme TinyKeyAES is BlockCipher:
    keygen() -> Bits(16):
      k <-$ Bits(16)
      return k
    encrypt(k: Bits(16), m: Bytes) -> Bytes:
      return AES128.encrypt(pt = m, key = k)
    decrypt(k: Bits(16), c: Bytes) -> Bytes:
      return AES128.decrypt(ct = c, key = k)

  theorem tiny_key_prp
    assuming PRP(AES128)
    claim: TinyKeyAES is PRP
    bound: Adv(PRP(AES128))
  proof:
    by reduce PRP(AES128) using R_Tiny
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let est = rep.theorems[0].complexity.as_ref().expect("estimate");
    assert_eq!(est.overall_provable_bits, 16.0);
    assert_eq!(est.components[0].direct_quantum_bits, Some(8.0));
}

#[test]
fn legacy_generic_and_model_assumption_arguments_still_resolve() {
    let src = r#"
level L2
import std.assump.{DDH, PRF}

module GenericArgsDemo(secparam lambda = 128):
  stub F: (Bits(128), Bits(128)) -> Bits(128)

  theorem generic_args_ok
    assuming DDH(G), PRF(F), PRF(GGM)
    claim: Real_G ~= Ideal_G
    bound: Adv(DDH(G)) + Adv(PRF(F)) + Adv(PRF(GGM))
  proof:
    Real_G ~> Ideal_G by reduce DDH(G) using R_G | loss: Adv(DDH(G)) + Adv(PRF(F)) + Adv(PRF(GGM))
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let diags = all_diags(&rep);
    assert!(
        !diags
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION_ARG"),
        "declared stub / generic group / GGM must resolve: {diags:?}"
    );
}

#[test]
fn estimator_and_assumption_resolver_contain_no_name_based_family_matches() {
    // Spec 16 §J.3 / Wave S3 exit gate: family decisions must go through
    // resolved catalog IDs/metadata, never lowercase substring matching.
    fn collect_rs_files(dir: &std::path::Path, out: &mut Vec<PathBuf>) {
        let entries = std::fs::read_dir(dir)
            .unwrap_or_else(|e| panic!("read dir {}: {e}", dir.display()));
        for entry in entries {
            let path = entry
                .unwrap_or_else(|e| panic!("read dir entry {}: {e}", dir.display()))
                .path();
            if path.is_dir() {
                collect_rs_files(&path, out);
            } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
                out.push(path);
            }
        }
    }

    let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    for name in ["estimator", "assumption_resolve"] {
        let single_file = src_dir.join(format!("{name}.rs"));
        let mut files = Vec::new();
        if single_file.is_file() {
            files.push(single_file);
        } else {
            let mod_dir = src_dir.join(name);
            collect_rs_files(&mod_dir, &mut files);
        }
        files.sort();
        assert!(
            !files.is_empty(),
            "expected at least one .rs file for {name} under {}",
            src_dir.display()
        );
        for path in files {
            let src = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            assert!(
                !src.contains("to_ascii_lowercase"),
                "{} must not contain lowercase name-based classification",
                path.display()
            );
            assert!(
                !src.contains("contains(\""),
                "{} must not contain substring family matching",
                path.display()
            );
        }
    }
}

#[test]
fn statistical_shape_constant_and_negl_estimation_rules() {
    // ES-01: tiny exact constants cost -log2(c) bits, never lambda.
    let mut p = RefineProfile::default();
    p.target_bits = Some(256.0);
    p.lambda = Some(256.0);
    let est = estimate_theorem(
        "tiny",
        &parse_bound_str("1 / 2^100"),
        &p,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est.overall_provable_bits, 100.0);

    // ES-12: linear statistical terms use the Grover factor, not BirthdayBound.
    let mut p = RefineProfile::default();
    p.target_bits = Some(128.0);
    p.lambda = Some(224.0);
    p.lambda_explicit_in_refine = true;
    p.explicit_params.insert("q_D".to_string(), "2^20".to_string());
    let est = estimate_theorem(
        "linear",
        &parse_bound_str("q_D / 2^224"),
        &p,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est.components[0].estimator, "GroverBound");
    assert_eq!(est.components[0].direct_quantum_bits, Some(102.0));

    let mut p = RefineProfile::default();
    p.target_bits = Some(128.0);
    p.lambda = Some(256.0);
    p.lambda_explicit_in_refine = true;
    p.q_h = Some(2f64.powi(40));
    let est = estimate_theorem(
        "collision",
        &parse_bound_str("q_H^2 / 2^lambda"),
        &p,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est.components[0].estimator, "BirthdayBound");
    assert_eq!(est.components[0].direct_classical_bits, 176.0);

    // ES-14: negl(lambda) is asymptotic (0 concrete bits), not lambda bits.
    let mut p = RefineProfile::default();
    p.target_bits = Some(128.0);
    p.lambda = Some(128.0);
    let est = estimate_theorem(
        "negl",
        &parse_bound_str("negl(lambda)"),
        &p,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est.overall_provable_bits, 0.0);
}

#[test]
fn invalid_mlwe_parameters_fail_closed_in_public_estimator() {
    // ES-03 follow-up: eta=10000 swamps q=3329 and must not report 448.8 b.
    let (c, q, beta) = proofoven_prover::estimate_mlwe_core_svp(256, 3, 3329, 10_000.0);
    assert_eq!((c, q, beta), (0.0, 0.0, 0));
}

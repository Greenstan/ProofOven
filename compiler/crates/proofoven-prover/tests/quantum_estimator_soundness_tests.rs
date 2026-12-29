//! Quantum soundness, Shor-broken assumption classification, lattice Core-SVP (LWE/SIS/NTCF),
//! `refine.estimators:` override wiring, and `threat:` quantum auto-propagation tests.

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::{
    estimate_ir, estimate_sis_core_svp, is_shor_broken_assumption, prove_ir, ProverConfig,
};

fn compile_and_prove(
    src: &str,
    cfg: &ProverConfig,
) -> (proofoven_ir::CompileResult, proofoven_prover::ProverReport) {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, cfg);
    (compiled, report)
}

fn find_thm<'a>(
    report: &'a proofoven_prover::ProverReport,
    name: &str,
) -> &'a proofoven_prover::TheoremProofReport {
    report
        .theorems
        .iter()
        .find(|t| t.theorem_name == name)
        .unwrap_or_else(|| {
            panic!(
                "theorem '{name}' not found; available: {:?}",
                report
                    .theorems
                    .iter()
                    .map(|t| &t.theorem_name)
                    .collect::<Vec<_>>()
            )
        })
}

// ============================================================================
// 1. Shor-Broken Classification & No False Positives
// ============================================================================

#[test]
fn shor_broken_classification_covers_factoring_and_dlog_without_false_positives() {
    // Factoring / RSA / Hidden-Order family
    for shor in [
        "RSA",
        "RSA(2048)",
        "StrongRSA",
        "Strong_RSA",
        "Factor",
        "Factoring",
        "Fact(N)",
        "RSW",
        "RSW_TLP",
        "TLP",
        "TimeLockPuzzle",
        "VDF",
        "Wesolowski",
        "WesolowskiVDF",
        "AdaptiveRoot",
        "Adaptive_Root",
        "Rabin",
        "Paillier",
        "QR(N)",
        "Quadratic_Residuosity",
        "DCR",
        "Composite_Residuosity",
        "ClassGroup",
        "Class_Group",
        "GroupOrder",
        "Group_Order",
    ] {
        assert!(
            is_shor_broken_assumption(shor),
            "expected '{shor}' to be classified as Shor-broken"
        );
    }

    // Discrete-Log / ECC / Pairing family
    for shor in [
        "DDH(G)",
        "DLOG(G)",
        "CDH(G)",
        "ECDH",
        "ECDSA",
        "ElGamal",
        "Schnorr",
        "BLS",
        "BLS12-381",
        "SXDH",
        "Pairing",
        "BilinearMap",
        "Gap_DH",
        "Curve25519",
        "Ristretto255",
        "Ed25519",
        "X25519",
        "secp256k1",
        "P-192",
        "P192",
        "P-256",
        "P256",
        "P-384",
        "P384",
        "P-521",
        "P521",
        "BN254",
    ] {
        assert!(
            is_shor_broken_assumption(shor),
            "expected '{shor}' to be classified as Shor-broken"
        );
    }

    // Post-quantum & benign names MUST NOT false-positive!
    for safe in [
        "SecretPRF",
        "Correctness",
        "DirectH",
        "Security",
        "Protocol",
        "ArtifactHash",
        "SquareBound",
        "DescriptionHash",
        "SuccessProb",
        "LatticeTLP",
        "PQ_TLP",
        "PQTLP",
        "LWE_TLP",
        "MLWE_TLP",
        "HashTLP",
        "PostQuantumTLP",
        "PQ_VDF",
        "LatticeVDF",
        "STARK_VDF",
        "HashVDF",
        "SIS",
        "MSIS",
        "RingSIS",
        "MLWE",
        "RLWE",
        "CircSmallSecretLWE",
        "NTCF",
        "NTCF_HardcoreBit",
        "ML-KEM-768",
        "ML-DSA-65",
        "AES-256",
    ] {
        assert!(
            !is_shor_broken_assumption(safe),
            "false positive: '{safe}' MUST NOT be classified as Shor-broken"
        );
    }
}

// ============================================================================
// 2. RSW / TLP under `--quantum` AND under plain `prove_ir` with `threat: QPT`
// ============================================================================

#[test]
fn rsw_and_tlp_fail_quantum_adequacy_with_zero_quantum_bits() {
    let src_flag = r#"
level L2
theorem rsw_puzzle_security
  assuming RSW
  claim: Real_TLP ~= Ideal_TLP
  bound: Adv(RSW)
proof:
  Real_TLP ~> Ideal_TLP by reduce RSW using Red_RSW | loss: Adv(RSW)

theorem generic_tlp_security
  assuming TLP
  claim: Real_TLP2 ~= Ideal_TLP2
  bound: Adv(TLP)
proof:
  Real_TLP2 ~> Ideal_TLP2 by reduce TLP using Red_TLP | loss: Adv(TLP)
"#;
    let q_cfg = ProverConfig {
        quantum: true,
        ..ProverConfig::default()
    };
    let (_, rep_flag) = compile_and_prove(src_flag, &q_cfg);
    assert_eq!(rep_flag.verdict, OvenVerdict::Burnt);

    for name in ["rsw_puzzle_security", "generic_tlp_security"] {
        let thm = find_thm(&rep_flag, name);
        assert_eq!(thm.verdict, OvenVerdict::Burnt, "{name}: {:?}", thm.diagnostics);
        assert!(
            thm.diagnostics
                .iter()
                .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
            "{name} missing E_ADEQ_QUANTUM_BROKEN_ASSUMP: {:?}",
            thm.diagnostics
        );
        let est = thm.complexity.as_ref().unwrap();
        assert!(est.quantum_mode);
        assert_eq!(est.overall_provable_bits, 0.0, "{name}: {est:?}");
        assert_eq!(est.components[0].direct_quantum_bits, Some(0.0));
        assert!(
            est.param_fix_suggestions
                .iter()
                .any(|s| s.contains("Shor") && s.contains("LatticeTLP")),
            "expected PQ replacement suggestion for {name}: {:?}",
            est.param_fix_suggestions
        );
    }

    // Same RSW / TLP under PLAIN `prove_ir` (cfg.quantum == false) with `threat: malicious (QPT)`
    let src_qpt = r#"
level L2
theorem rsw_qpt_plain
  assuming RSW
  threat malicious (QPT)
  claim: Real_RSW ~= Ideal_RSW
  bound: Adv(RSW)
proof:
  Real_RSW ~> Ideal_RSW by reduce RSW using Red_RSW | loss: Adv(RSW)

theorem tlp_qpt_plain
  assuming TLP
  threat malicious (QPT)
  claim: Real_TLP ~= Ideal_TLP
  bound: Adv(TLP)
proof:
  Real_TLP ~> Ideal_TLP by reduce TLP using Red_TLP | loss: Adv(TLP)
"#;
    let (_, rep_plain) = compile_and_prove(src_qpt, &ProverConfig::default());
    assert_eq!(rep_plain.verdict, OvenVerdict::Burnt);
    for name in ["rsw_qpt_plain", "tlp_qpt_plain"] {
        let thm = find_thm(&rep_plain, name);
        assert_eq!(thm.verdict, OvenVerdict::Burnt, "{name}: {:?}", thm.diagnostics);
        assert!(
            thm.diagnostics
                .iter()
                .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
            "{name} missing E_ADEQ_QUANTUM_BROKEN_ASSUMP under plain QPT: {:?}",
            thm.diagnostics
        );
        let est = thm.complexity.as_ref().unwrap();
        assert!(est.quantum_mode, "{name} should auto-enable quantum_mode from threat: QPT");
        assert_eq!(est.overall_provable_bits, 0.0);
    }
}

// ============================================================================
// 3. Lattice Assumptions (`SIS`, `MSIS`, `NTCF_HardcoreBit`, `CircSmallSecretLWE`, `LatticeTLP`)
// ============================================================================

#[test]
fn sis_msis_ntcf_and_circ_small_secret_lwe_pass_quantum_core_svp_baked() {
    // Sanity check SIS Core-SVP helper directly
    let (sis_c, sis_q, sis_bkz) = estimate_sis_core_svp(256, 6, 8_380_417, 262_144.0);
    assert!(
        sis_c >= 180.0 && sis_q >= 164.0 && sis_bkz >= 600,
        "default ML-DSA-65 SIS should be >=180b classical / >=164b quantum, got ({sis_c}, {sis_q}, bkz={sis_bkz})"
    );
    // Weak SIS with beta >= q must collapse to 0.0 b
    let (triv_c, triv_q, _) = estimate_sis_core_svp(256, 6, 3329, 4000.0);
    assert_eq!(triv_c, 0.0);
    assert_eq!(triv_q, 0.0);

    let src = r#"
level L2
theorem sis_qpt_thm
  assuming SIS
  threat malicious (QPT)
  claim: Real_SIS ~= Ideal_SIS
  bound: Adv(SIS)
proof:
  Real_SIS ~> Ideal_SIS by reduce SIS using Red_SIS | loss: Adv(SIS)

theorem msis_qpt_thm
  assuming MSIS
  threat malicious (QPT)
  claim: Real_MSIS ~= Ideal_MSIS
  bound: Adv(MSIS)
proof:
  Real_MSIS ~> Ideal_MSIS by reduce MSIS using Red_MSIS | loss: Adv(MSIS)

theorem ntcf_qpt_thm
  assuming NTCF_HardcoreBit
  threat malicious (QPT)
  claim: Real_NTCF ~= Ideal_NTCF
  bound: Adv(NTCF_HardcoreBit)
proof:
  Real_NTCF ~> Ideal_NTCF by reduce NTCF_HardcoreBit using Red_NTCF | loss: Adv(NTCF_HardcoreBit)

theorem circ_lwe_qpt_thm
  assuming CircSmallSecretLWE
  threat malicious (QPT)
  claim: Real_CLWE ~= Ideal_CLWE
  bound: Adv(CircSmallSecretLWE)
proof:
  Real_CLWE ~> Ideal_CLWE by reduce CircSmallSecretLWE using Red_CLWE | loss: Adv(CircSmallSecretLWE)

theorem lattice_tlp_qpt_thm
  assuming LatticeTLP
  threat malicious (QPT)
  claim: Real_Ltlp ~= Ideal_Ltlp
  bound: Adv(LatticeTLP)
proof:
  Real_Ltlp ~> Ideal_Ltlp by reduce LatticeTLP using Red_Ltlp | loss: Adv(LatticeTLP)

refine sis_qpt_thm:
  params: n=256, k=6, q=8380417, beta_sis=262144

refine msis_qpt_thm:
  params: n=256, k=6, q=8380417, beta_sis=262144

refine ntcf_qpt_thm:
  params: n=256, k=3, q=3329, eta=2

refine circ_lwe_qpt_thm:
  params: n=256, k=3, q=3329, eta=2

refine lattice_tlp_qpt_thm:
  params: n=256, k=3, q=3329, eta=2
"#;

    // 1. Plain `prove_ir` (cfg.quantum == false, auto-propagated from `threat: malicious (QPT)`)
    // Spec 15 F3: L2 opaque `by reduce` hops yield `ParBaked` (not `Baked`) while quantum Core-SVP estimates stay >= 128b.
    let (_, rep_plain) = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(
        rep_plain.verdict,
        OvenVerdict::ParBaked,
        "all lattice QPT L2 theorems must pass adequacy (ParBaked under F3): {:?}",
        rep_plain.diagnostics
    );

    // 2. Explicit `--quantum`
    let q_cfg = ProverConfig {
        quantum: true,
        ..ProverConfig::default()
    };
    let (_, rep_q) = compile_and_prove(src, &q_cfg);
    assert_eq!(
        rep_q.verdict,
        OvenVerdict::ParBaked,
        "all lattice --quantum L2 theorems must pass adequacy (ParBaked under F3): {:?}",
        rep_q.diagnostics
    );

    for report in [&rep_plain, &rep_q] {
        for name in [
            "sis_qpt_thm",
            "msis_qpt_thm",
            "ntcf_qpt_thm",
            "circ_lwe_qpt_thm",
            "lattice_tlp_qpt_thm",
        ] {
            let thm = find_thm(report, name);
            assert_eq!(thm.verdict, OvenVerdict::ParBaked, "{name}: {:?}", thm.diagnostics);
            let est = thm.complexity.as_ref().unwrap();
            assert!(est.quantum_mode, "{name} must have quantum_mode=true");
            assert!(
                est.overall_provable_bits >= 128.0,
                "{name} must achieve >= 128 b quantum Core-SVP, got {est:?}"
            );
            assert!(
                est.components[0].estimator.contains("CoreSVP"),
                "{name} must use CoreSVP estimator (not Grover!), got {}",
                est.components[0].estimator
            );
        }
    }
}

// ============================================================================
// 4. `refine { estimators: ... }` Wiring & Soundness Guard on Shor-Broken Assumptions
// ============================================================================

#[test]
fn refine_estimators_overrides_scores_and_cannot_cheat_shor_broken_assumptions() {
    let src = r#"
level L2
theorem sis_custom_strong
  assuming SIS(n, q)
  threat malicious (QPT)
  claim: Real_S1 ~= Ideal_S1
  bound: Adv(SIS(n, q))
proof:
  Real_S1 ~> Ideal_S1 by reduce SIS(n, q) using Red_S1 | loss: Adv(SIS(n, q))

theorem sis_custom_weak
  assuming SIS(n, q)
  threat malicious (QPT)
  claim: Real_S2 ~= Ideal_S2
  bound: Adv(SIS(n, q))
proof:
  Real_S2 ~> Ideal_S2 by reduce SIS(n, q) using Red_S2 | loss: Adv(SIS(n, q))

theorem ntcf_custom_preset
  assuming NTCF_HardcoreBit
  threat malicious (QPT)
  claim: Real_N1 ~= Ideal_N1
  bound: Adv(NTCF_HardcoreBit)
proof:
  Real_N1 ~> Ideal_N1 by reduce NTCF_HardcoreBit using Red_N1 | loss: Adv(NTCF_HardcoreBit)

theorem lwe_inline_override
  assuming LWE
  threat malicious (QPT)
  claim: Real_L1 ~= Ideal_L1
  bound: Adv(LWE)
proof:
  Real_L1 ~> Ideal_L1 by reduce LWE using Red_L1 | loss: Adv(LWE)

theorem rsw_cheat_attempt
  assuming RSW
  threat malicious (QPT)
  claim: Real_R ~= Ideal_R
  bound: Adv(RSW)
proof:
  Real_R ~> Ideal_R by reduce RSW using Red_R | loss: Adv(RSW)

refine sis_custom_strong:
  target: quantum 128 bits
  estimators:
    SIS = SIS(n=256, k=6, q=8380417, beta=2^18)

refine sis_custom_weak:
  target: quantum 128 bits
  estimators:
    SIS = SIS(n=256, k=1, q=8380417, beta=2^18)

refine ntcf_custom_preset:
  target: quantum 128 bits
  estimators:
    NTCF_HardcoreBit = ML-KEM-1024

refine lwe_inline_override {
  target: quantum 128 bits;
  estimators: LWE = LWE(n=768, q=3329, sigma=3.2)
}

refine rsw_cheat_attempt:
  target: quantum 128 bits
  estimators:
    RSW = ML-KEM-1024
"#;

    let (_, rep) = compile_and_prove(src, &ProverConfig::default());

    let strong = find_thm(&rep, "sis_custom_strong");
    let weak = find_thm(&rep, "sis_custom_weak");
    // Spec 15 F3: L2 opaque reductions yield ParBaked (never BurntWeak when >= 128b).
    assert_eq!(strong.verdict, OvenVerdict::ParBaked, "{:?}", strong.diagnostics);
    assert_eq!(weak.verdict, OvenVerdict::BurntWeak, "{:?}", weak.diagnostics);
    let strong_est = strong.complexity.as_ref().unwrap();
    let weak_est = weak.complexity.as_ref().unwrap();
    assert!(
        strong_est.overall_provable_bits > weak_est.overall_provable_bits + 100.0,
        "SIS override must measurably change score: strong={} vs weak={}",
        strong_est.overall_provable_bits,
        weak_est.overall_provable_bits
    );
    assert!(strong_est.components[0].estimator.contains("SIS-CoreSVP(n=256,k=6"));
    assert!(weak_est.components[0].estimator.contains("SIS-CoreSVP(n=256,k=1"));

    let ntcf = find_thm(&rep, "ntcf_custom_preset");
    assert_eq!(ntcf.verdict, OvenVerdict::ParBaked, "{:?}", ntcf.diagnostics);
    let ntcf_est = ntcf.complexity.as_ref().unwrap();
    assert!((ntcf_est.overall_provable_bits - 230.0).abs() <= 0.5, "{ntcf_est:?}");
    assert!(ntcf_est.components[0].estimator.contains("ML-KEM-1024"));

    let lwe = find_thm(&rep, "lwe_inline_override");
    assert_eq!(lwe.verdict, OvenVerdict::ParBaked, "{:?}", lwe.diagnostics);
    let lwe_est = lwe.complexity.as_ref().unwrap();
    assert!(lwe_est.overall_provable_bits >= 128.0, "{lwe_est:?}");
    assert!(
        lwe_est.components[0].estimator.contains("LWE-CoreSVP(n=768,q=3329"),
        "inline refine estimators override was not applied: {}",
        lwe_est.components[0].estimator
    );

    // Soundness guard: RSW override to ML-KEM-1024 MUST NOT raise quantum bits above 0.0!
    let rsw = find_thm(&rep, "rsw_cheat_attempt");
    assert_eq!(rsw.verdict, OvenVerdict::Burnt);
    assert!(rsw
        .diagnostics
        .iter()
        .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"));
    let rsw_est = rsw.complexity.as_ref().unwrap();
    assert_eq!(rsw_est.overall_provable_bits, 0.0, "{rsw_est:?}");
    assert_eq!(rsw_est.components[0].direct_quantum_bits, Some(0.0));
    assert!(
        rsw_est.components[0].estimator.contains("[Shor-broken]"),
        "expected [Shor-broken] tag on overridden RSW label, got {}",
        rsw_est.components[0].estimator
    );
}

// ============================================================================
// 5. Auto-Propagation of `threat: quantum prover (QPT)` (Plain `prove_ir` & `estimate_ir`)
// ============================================================================

#[test]
fn plain_prove_ir_auto_propagates_qpt_threat_and_enforces_quantum_bits() {
    let src = r#"
level L2
protocol QuantumProto
  threat quantum prover (QPT)
:
  round 1:
    P -> V: msg

theorem sym_128_fails_under_qpt
  assuming PRF
  threat quantum prover (QPT)
  claim: Real_S128 ~= Ideal_S128
  bound: Adv(PRF)
proof:
  Real_S128 ~> Ideal_S128 by reduce PRF using Red_128 | loss: Adv(PRF)

theorem sym_256_passes_under_qpt
  assuming PRF
  threat quantum prover (QPT)
  claim: Real_S256 ~= Ideal_S256
  bound: Adv(PRF)
proof:
  Real_S256 ~> Ideal_S256 by reduce PRF using Red_256 | loss: Adv(PRF)

theorem proto_inherited_qpt_rejects_128
  assuming PRF
  claim: QuantumProto ~= Ideal_QP
  bound: Adv(PRF)
proof:
  QuantumProto ~> Ideal_QP by reduce PRF using Red_QP | loss: Adv(PRF)

assumption SecretPRF:
  game Real:
    x <-$ Z_q
    return x
  game Ideal:
    x <-$ Z_q
    return x

assumption DirectH:
  game Real:
    x <-$ Z_q
    return x
  game Ideal:
    x <-$ Z_q
    return x

assumption Correctness:
  game Real:
    x <-$ Z_q
    return x
  game Ideal:
    x <-$ Z_q
    return x

theorem benign_names_no_shor_false_positive
  assuming SecretPRF, Correctness, DirectH
  threat quantum prover (QPT)
  claim: Real_Benign ~= Ideal_Benign
  bound: Adv(SecretPRF) + Adv(Correctness) + Adv(DirectH)
proof:
  Real_Benign
    ~> H1           by reduce SecretPRF using Red_1 | loss: Adv(SecretPRF)
    ~> H2           by reduce Correctness using Red_2 | loss: Adv(Correctness)
    ~> Ideal_Benign by reduce DirectH using Red_3 | loss: Adv(DirectH)

refine sym_128_fails_under_qpt:
  params: cipher = AES-128

refine sym_256_passes_under_qpt:
  params: cipher = AES-256

refine proto_inherited_qpt_rejects_128:
  params: cipher = AES-128

refine benign_names_no_shor_false_positive:
  profile: lambda = 256
"#;

    // Plain default config: cfg.quantum == false!
    let (compiled, rep) = compile_and_prove(src, &ProverConfig::default());

    let t128 = find_thm(&rep, "sym_128_fails_under_qpt");
    assert_eq!(t128.verdict, OvenVerdict::BurntWeak, "{:?}", t128.diagnostics);
    let e128 = t128.complexity.as_ref().unwrap();
    assert!(e128.quantum_mode);
    assert!((e128.overall_provable_bits - 64.0).abs() <= 0.2, "{e128:?}");

    let t256 = find_thm(&rep, "sym_256_passes_under_qpt");
    // Spec 15 F3: L2 opaque reductions yield ParBaked (while passing quantum adequacy).
    assert_eq!(t256.verdict, OvenVerdict::ParBaked, "{:?}", t256.diagnostics);
    let e256 = t256.complexity.as_ref().unwrap();
    assert!(e256.quantum_mode);
    assert!((e256.overall_provable_bits - 128.0).abs() <= 0.2, "{e256:?}");

    let tproto = find_thm(&rep, "proto_inherited_qpt_rejects_128");
    assert_eq!(tproto.verdict, OvenVerdict::BurntWeak, "{:?}", tproto.diagnostics);
    let eproto = tproto.complexity.as_ref().unwrap();
    assert!(eproto.quantum_mode);
    assert!((eproto.overall_provable_bits - 64.0).abs() <= 0.2, "{eproto:?}");

    let tbenign = find_thm(&rep, "benign_names_no_shor_false_positive");
    assert_eq!(tbenign.verdict, OvenVerdict::ParBaked, "{:?}", tbenign.diagnostics);
    assert!(
        !tbenign
            .diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "benign names must not trigger E_ADEQ_QUANTUM_BROKEN_ASSUMP: {:?}",
        tbenign.diagnostics
    );

    // Also verify `estimate_ir` auto-propagates `threat:` quantum mode when cfg.quantum == false!
    let ests = estimate_ir(&compiled.ir, &ProverConfig::default());
    let est_128 = ests
        .iter()
        .find(|e| e.target_name == "sym_128_fails_under_qpt")
        .unwrap();
    assert!(est_128.quantum_mode);
    assert!((est_128.overall_provable_bits - 64.0).abs() <= 0.2);

    let est_proto = ests
        .iter()
        .find(|e| e.target_name == "proto_inherited_qpt_rejects_128")
        .unwrap();
    assert!(est_proto.quantum_mode);
    assert!((est_proto.overall_provable_bits - 64.0).abs() <= 0.2);
}

// ============================================================================
// 6. Explicit PQ Hybrid Guard & Classical-Threat Parity
// ============================================================================

#[test]
fn explicit_pq_hybrid_is_exempt_and_classical_rsw_3072_passes_classically() {
    let src = r#"
level L2
theorem x25519_mlkem_hybrid_kem
  assuming X25519, MLWE
  threat malicious (QPT)
  claim: Real_Hybrid ~= Ideal_Hybrid
  bound: Adv(MLWE)
proof:
  Real_Hybrid ~> Ideal_Hybrid by reduce MLWE using Red_Hyb | loss: Adv(MLWE)

theorem rsw_3072_classical_ok
  assuming RSW
  threat malicious (PPT)
  claim: Real_RSW_C ~= Ideal_RSW_C
  bound: Adv(RSW)
proof:
  Real_RSW_C ~> Ideal_RSW_C by reduce RSW using Red_RSW_C | loss: Adv(RSW)

refine x25519_mlkem_hybrid_kem:
  params: n=256, k=3, q=3329, eta=2

refine rsw_3072_classical_ok:
  target: classical 128 bits
  params: modulus = 3072
"#;
    let (_, rep) = compile_and_prove(src, &ProverConfig::default());

    let hyb = find_thm(&rep, "x25519_mlkem_hybrid_kem");
    // Spec 15 F3: L2 opaque reductions yield ParBaked (not Burnt / BurntWeak).
    assert_eq!(hyb.verdict, OvenVerdict::ParBaked, "{:?}", hyb.diagnostics);
    assert!(!hyb
        .diagnostics
        .iter()
        .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"));

    let rsw_c = find_thm(&rep, "rsw_3072_classical_ok");
    assert_eq!(rsw_c.verdict, OvenVerdict::ParBaked, "{:?}", rsw_c.diagnostics);
    let est_c = rsw_c.complexity.as_ref().unwrap();
    assert!(!est_c.quantum_mode);
    assert!(est_c.overall_provable_bits >= 128.0, "{est_c:?}");
}

#[test]
fn estimator_directives_cover_gnfs_pollard_rho_grover_mldsa_lwe_and_json_compat() {
    let src = r#"
level L2
protocol QptProto
  threat malicious (QPT)
:
  round 1:
    P -> V: msg

theorem proto_qpt_rejects_ddh
  assuming DDH(G)
  claim: QptProto ~= Ideal_Qpt
  bound: Adv(DDH(G))
proof:
  QptProto ~> Ideal_Qpt by reduce DDH(G) using Red_DDH | loss: Adv(DDH(G))

theorem dir_gnfs_3072
  assuming RSA
  claim: Real_G ~= Ideal_G
  bound: Adv(RSA)
proof:
  Real_G ~> Ideal_G by reduce RSA using Red_G | loss: Adv(RSA)

theorem dir_pollard_p384
  assuming DDH(G)
  claim: Real_P ~= Ideal_P
  bound: Adv(DDH(G))
proof:
  Real_P ~> Ideal_P by reduce DDH(G) using Red_P | loss: Adv(DDH(G))

assumption CustomSym:
  game Real:
    x <-$ Z_q
    return x
  game Ideal:
    x <-$ Z_q
    return x

theorem dir_grover_256
  assuming CustomSym
  threat malicious (QPT)
  claim: Real_Sym ~= Ideal_Sym
  bound: Adv(CustomSym)
proof:
  Real_Sym ~> Ideal_Sym by reduce CustomSym using Red_Sym | loss: Adv(CustomSym)

theorem dir_mldsa_and_lwe256
  assuming MSIS, NTCF_HardcoreBit
  threat malicious (QPT)
  claim: Real_PQ ~= Ideal_PQ
  bound: Adv(MSIS) + Adv(NTCF_HardcoreBit)
proof:
  Real_PQ
    ~> H_mid    by reduce MSIS using Red_M | loss: Adv(MSIS)
    ~> Ideal_PQ by reduce NTCF_HardcoreBit using Red_N | loss: Adv(NTCF_HardcoreBit)

refine dir_gnfs_3072:
  estimators:
    RSA = GNFS(3072)

refine dir_pollard_p384:
  params: G = P384
  estimators:
    DDH(G) = PollardRho(P-384)

refine dir_grover_256:
  estimators:
    CustomSym = Grover(256)

refine dir_mldsa_and_lwe256:
  estimators:
    MSIS = ML-DSA-65
    NTCF_HardcoreBit = LWE-256
"#;

    let (_, rep) = compile_and_prove(src, &ProverConfig::default());

    let pq_ddh = find_thm(&rep, "proto_qpt_rejects_ddh");
    assert_eq!(pq_ddh.verdict, OvenVerdict::Burnt);
    assert!(pq_ddh
        .diagnostics
        .iter()
        .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"));

    let gnfs = find_thm(&rep, "dir_gnfs_3072");
    // Spec 15 F3: L2 opaque reductions yield ParBaked while estimator overrides stay exact.
    assert_eq!(gnfs.verdict, OvenVerdict::ParBaked, "{:?}", gnfs.diagnostics);
    let gnfs_est = gnfs.complexity.as_ref().unwrap();
    assert!(gnfs_est.overall_provable_bits >= 128.0);
    assert_eq!(gnfs_est.components[0].estimator, "GNFS(3072)");

    let prho = find_thm(&rep, "dir_pollard_p384");
    assert_eq!(prho.verdict, OvenVerdict::ParBaked, "{:?}", prho.diagnostics);
    let prho_est = prho.complexity.as_ref().unwrap();
    assert!((prho_est.overall_provable_bits - 192.0).abs() <= 0.2);
    assert_eq!(prho_est.components[0].estimator, "PollardRho/GGM(P-384)");

    let grov = find_thm(&rep, "dir_grover_256");
    assert_eq!(grov.verdict, OvenVerdict::ParBaked, "{:?}", grov.diagnostics);
    let grov_est = grov.complexity.as_ref().unwrap();
    assert!(grov_est.quantum_mode);
    assert!((grov_est.overall_provable_bits - 128.0).abs() <= 0.2);
    assert!(grov_est.components[0].estimator.contains("256-bit"));

    let pq = find_thm(&rep, "dir_mldsa_and_lwe256");
    assert_eq!(pq.verdict, OvenVerdict::ParBaked, "{:?}", pq.diagnostics);
    let pq_est = pq.complexity.as_ref().unwrap();
    assert!(pq_est.quantum_mode);
    assert!(pq_est.overall_provable_bits >= 128.0, "{pq_est:?}");
    assert!(pq_est
        .components
        .iter()
        .any(|c| c.estimator == "CoreSVP(ML-DSA-65)"));
    assert!(pq_est
        .components
        .iter()
        .any(|c| c.estimator.contains("LWE-256")));

    // Backwards-compatible JSON deserialization without `quantum_mode` field
    let legacy_json = r#"{
        "target_name": "legacy_thm",
        "regime": "Computational",
        "metric": "BrFixed",
        "target_bits": 128.0,
        "overall_provable_bits": 128.0,
        "tightness_gap_bits": 0.0,
        "bottleneck": "PRF",
        "components": [],
        "param_fix_suggestions": []
    }"#;
    let decoded: proofoven_prover::ComplexityEstimate =
        serde_json::from_str(legacy_json).expect("legacy ComplexityEstimate JSON must deserialize");
    assert!(!decoded.quantum_mode);
}

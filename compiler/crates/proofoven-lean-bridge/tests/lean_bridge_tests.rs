use proofoven_ir::{OvenVerdict, ProtoItem, TheoremItem, TypedIr};
use proofoven_lean_bridge::audit::{
    compute_bijection, contains_sorry_token, extract_soundness_theorems,
};
use proofoven_lean_bridge::emit::{emit_lrat_check_lean, sanitize_ident};
use proofoven_lean_bridge::runner::{clear_cache, verify_lean_source};
use proofoven_lean_bridge::{
    audit_axioms_and_bijection, emit_lean_certificate, verify_lrat_payload, verify_with_lean,
};
use proofoven_prover::{
    HopStatus, HopVerification, ProverReport, SecurityRegime, TheoremProofReport,
};
use proofoven_rewrite::{RewriteProofTrace, RewriteStep};
use proofoven_syntax::{Level, SourceFile, Span};
use std::collections::BTreeSet;
use std::path::PathBuf;

fn lean_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../lean")
}

fn make_ir(level: Level, protos: Vec<ProtoItem>, theorems: Vec<TheoremItem>) -> TypedIr {
    let source = "// test fixture".to_string();
    let digest = blake3::hash(source.as_bytes()).to_hex().to_string();
    TypedIr {
        blake3_digest: digest.clone(),
        proof_pure_digest: digest,
        level,
        bitword_items: Vec::new(),
        alglatq_items: Vec::new(),
        proto_items: protos,
        zktx_items: Vec::new(),
        theorem_items: theorems,
        effects: Vec::new(),
        bigo_estimates: Vec::new(),
        schemes: Vec::new(),
        stripped_non_semantic_count: 0,
        ast: SourceFile {
            items: Vec::new(),
            source,
        },
    }
}

fn make_proto(name: &str, rounds: &str, stateful: bool, has_verify: bool) -> ProtoItem {
    ProtoItem {
        name: name.to_string(),
        realizes: Some(format!("F_{name}")),
        declared_parties: vec!["Alice".to_string(), "Bob".to_string()],
        parties: vec!["Alice".to_string(), "Bob".to_string()],
        rounds_expr: rounds.to_string(),
        stateful,
        requires: Vec::new(),
        assuming: Vec::new(),
        threat: None,
        has_verify,
        has_replay_guard: true,
        span: Span::default(),
    }
}

fn make_hop(
    from: &str,
    to: &str,
    strategy: &str,
    loss_expr: &str,
    status: HopStatus,
    trace: Option<RewriteProofTrace>,
    detail: &str,
) -> HopVerification {
    HopVerification {
        case_name: "main".to_string(),
        from_game: from.to_string(),
        to_game: to.to_string(),
        strategy: strategy.to_string(),
        loss_expr: loss_expr.to_string(),
        status,
        proof_trace: trace,
        reduction_real_trace: None,
        reduction_ideal_trace: None,
        detail: detail.to_string(),
    }
}

fn make_report(
    name: &str,
    regime: SecurityRegime,
    claimed_bound: &str,
    hops: Vec<HopVerification>,
    admit_count: usize,
    verdict: OvenVerdict,
) -> ProverReport {
    ProverReport {
        verdict,
        theorems: vec![TheoremProofReport {
            theorem_name: name.to_string(),
            protocol_blake3: blake3::hash(name.as_bytes()).to_hex().to_string(),
            verdict,
            regime,
            claimed_bound: claimed_bound.to_string(),
            summed_hop_bound: claimed_bound.to_string(),
            bound_algebra_valid: true,
            hops,
            admit_count,
            complexity: None,
            diagnostics: Vec::new(),
            linkage_note: None,
            scheme_notion_claim: None,
            sim_claim: None,
        }],
        diagnostics: Vec::new(),
    }
}

#[test]
fn live_perfect_it_certificates_verify_with_lean4() {
    let root = lean_root();

    let cases = vec![
        (
            "OTP_Perfect_Secrecy",
            "0",
            vec![make_hop(
                "G_real",
                "G_ideal",
                "egg_equiv",
                "0",
                HopStatus::Verified,
                Some(RewriteProofTrace {
                    lhs: "(xor m (sample uniform))".to_string(),
                    rhs: "(sample uniform)".to_string(),
                    steps: Vec::new(),
                    used_rules: vec!["xor_uniform_pad".to_string()],
                    replayed_valid: true,
                }),
                "one-time pad masking equivalence",
            )],
        ),
        (
            "Shamir_Threshold_IT",
            "0",
            vec![make_hop(
                "G0",
                "G1",
                "statistical_lagrange",
                "0",
                HopStatus::Verified,
                None,
                "t-1 shares independent of secret",
            )],
        ),
        (
            "Vigenere_OneTime_IT",
            "0",
            vec![make_hop(
                "G_vig_real",
                "G_vig_ideal",
                "egg_equiv",
                "0",
                HopStatus::Verified,
                Some(RewriteProofTrace {
                    lhs: "(add_mod26 m (sample uniform26))".to_string(),
                    rhs: "(sample uniform26)".to_string(),
                    steps: Vec::new(),
                    used_rules: vec!["alpha26_add_uniform".to_string()],
                    replayed_valid: true,
                }),
                "m >= n modular shift uniformity",
            )],
        ),
    ];

    for (thm_name, bound, hops) in cases {
        let ir = make_ir(
            Level::L3,
            vec![make_proto(thm_name, "1", false, false)],
            vec![TheoremItem {
                name: thm_name.to_string(),
                claim: Some("game_indist".to_string()),
                bound: Some(bound.to_string()),
                assuming: Vec::new(),
                requires: Vec::new(),
                threat: None,
                hop_count: hops.len(),
                admit_count: 0,
                span: Span::default(),
            }],
        );
        let report = make_report(
            thm_name,
            SecurityRegime::PerfectIT,
            bound,
            hops,
            0,
            OvenVerdict::Baked,
        );

        let result = verify_with_lean(&ir, &report, &root)
            .unwrap_or_else(|e| panic!("{thm_name} Lean invocation failed: {e}"));

        assert!(
            result.verified,
            "{thm_name} failed Lean 4 verification.\nstderr:\n{}\nsource:\n{}",
            result.stderr, result.lean_source
        );
        assert!(
            result.axiom_audit_clean,
            "{thm_name} failed axiom audit: {:?}\nstderr:\n{}",
            result.axioms_used, result.stderr
        );
        assert!(!result.axioms_used.iter().any(|a| a == "sorryAx"));
        assert!(result.lean_source.contains("ProofCertificateV1 String"));
        assert!(result.lean_source.contains("isStrictL3Valid = true := by decide"));
        assert!(result.lean_source.contains("checkCryptoExprHopChain"));
        assert!(result.lean_source.contains("hop_chain_bound_sound"));
        assert!(result.lean_source.contains("ResourceGrade.seq_assoc"));
        assert!(result.lean_source.contains("CostExpr.add_assoc"));
    }
}

#[test]
fn live_computational_multihop_certificates_verify_with_lean4() {
    let root = lean_root();

    let cases = vec![
        (
            "ElGamal_IND_CPA",
            "1 * Adv_DDH + q * Adv_DDH",
            vec!["DDH".to_string()],
            "game_indist",
            vec![
                make_hop(
                    "G0",
                    "G1",
                    "egg_equiv",
                    "0",
                    HopStatus::Verified,
                    None,
                    "inline keygen",
                ),
                make_hop(
                    "G1",
                    "G2",
                    "assumption_reduction:DDH",
                    "1 * Adv_DDH",
                    HopStatus::Verified,
                    None,
                    "replace g^(xy) with g^z",
                ),
                make_hop(
                    "G2",
                    "G3",
                    "hybrid_lift",
                    "q * Adv_DDH",
                    HopStatus::Verified,
                    None,
                    "lift over q queries via DDH",
                ),
            ],
        ),
        (
            "Schnorr_FS_EUF_CMA",
            "2 * q * Adv_DL + q^2 / 2^lambda",
            vec!["DL".to_string(), "ROM".to_string()],
            "sim_secure",
            vec![
                make_hop(
                    "G0",
                    "G1",
                    "bad_event",
                    "q^2 / 2^lambda",
                    HopStatus::Verified,
                    None,
                    "bad_collision_transcript",
                ),
                make_hop(
                    "G1",
                    "G2",
                    "tree_forking",
                    "2 * q * Adv_DL",
                    HopStatus::Verified,
                    None,
                    "general fork arity 2",
                ),
            ],
        ),
        (
            "PSI_CA_UC",
            "n * Adv_DDH + Adv_PRF + 1/4",
            vec!["DDH".to_string(), "PRF".to_string()],
            "uc_realizes",
            vec![
                make_hop(
                    "G_real",
                    "G1",
                    "egg_equiv",
                    "0",
                    HopStatus::Verified,
                    Some(RewriteProofTrace {
                        lhs: "(perm (mask x))".to_string(),
                        rhs: "(mask (perm x))".to_string(),
                        steps: Vec::new(),
                        used_rules: vec!["perm_comm_mask".to_string()],
                        replayed_valid: true,
                    }),
                    "permute blinded set",
                ),
                make_hop(
                    "G1",
                    "G2",
                    "hybrid_lift",
                    "n * Adv_DDH",
                    HopStatus::Verified,
                    None,
                    "n-element DDH hybrid",
                ),
                make_hop(
                    "G2",
                    "G3",
                    "assumption_reduction:PRF",
                    "Adv_PRF",
                    HopStatus::Verified,
                    None,
                    "replace PRF with random function",
                ),
                make_hop(
                    "G3",
                    "G_ideal",
                    "qrom_o2h",
                    "1/4",
                    HopStatus::Verified,
                    None,
                    "O2H extraction step",
                ),
            ],
        ),
    ];

    for (name, bound, assuming, claim, hops) in cases {
        let ir = make_ir(
            Level::L3,
            vec![
                make_proto(name, "2", true, true),
                make_proto(&format!("{name}_aux"), "1", false, false),
            ],
            vec![TheoremItem {
                name: name.to_string(),
                claim: Some(claim.to_string()),
                bound: Some(bound.to_string()),
                assuming,
                requires: Vec::new(),
                threat: None,
                hop_count: hops.len(),
                admit_count: 0,
                span: Span::default(),
            }],
        );
        let report = make_report(
            name,
            SecurityRegime::Computational,
            bound,
            hops,
            0,
            OvenVerdict::Baked,
        );

        let result = verify_with_lean(&ir, &report, &root)
            .unwrap_or_else(|e| panic!("{name} Lean invocation failed: {e}"));

        assert!(
            result.verified,
            "{name} failed Lean 4 verification.\nstderr:\n{}\nsource:\n{}",
            result.stderr, result.lean_source
        );
        assert!(
            result.axiom_audit_clean,
            "{name} failed axiom audit: {:?}",
            result.axioms_used
        );
    }
}

#[test]
fn live_l3_admit_hop_is_rejected_by_lean_kernel() {
    let root = lean_root();

    // Direct open admitHop at L3
    let ir = make_ir(Level::L3, vec![make_proto("AdmitTest", "1", false, false)], Vec::new());
    let report = make_report(
        "AdmitDirect",
        SecurityRegime::Computational,
        "Adv_DDH",
        vec![
            make_hop("G0", "G1", "egg_equiv", "0", HopStatus::Verified, None, "ok"),
            make_hop(
                "G1",
                "G2",
                "admit",
                "Adv_DDH",
                HopStatus::Admitted,
                None,
                "unfinished gap",
            ),
        ],
        1,
        OvenVerdict::ParBaked,
    );

    let res = verify_with_lean(&ir, &report, &root).expect("Lean invocation should run");
    assert!(!res.verified, "Lean 4 kernel MUST reject open admitHop at L3!");
    assert!(res.lean_source.contains(".admitHop"));
    assert!(!res.stderr.is_empty(), "expected Lean kernel diagnostic on stderr");

    // Nested admit inside hybridLift at L3
    let hybrid_admit = make_report(
        "AdmitHybrid",
        SecurityRegime::Computational,
        "n * Adv_DDH",
        vec![make_hop(
            "G0",
            "G1",
            "hybrid_lift",
            "n * Adv_DDH",
            HopStatus::Admitted,
            None,
            "unproved inner hybrid step",
        )],
        1,
        OvenVerdict::ParBaked,
    );
    let res2 = verify_with_lean(&ir, &hybrid_admit, &root).expect("Lean invocation should run");
    assert!(!res2.verified, "Lean 4 kernel MUST reject admitted hybridLift at L3!");
    assert!(res2.lean_source.contains(".hybridLift"));
    assert!(res2.lean_source.contains(".admitHop"));

    // Unlogged admit_count > 0 with empty hops list at L3
    let unlogged = make_report(
        "AdmitUnlogged",
        SecurityRegime::Computational,
        "0",
        Vec::new(),
        1,
        OvenVerdict::ParBaked,
    );
    let res3 = verify_with_lean(&ir, &unlogged, &root).expect("Lean invocation should run");
    assert!(!res3.verified, "Lean 4 kernel MUST reject unlogged admit_count at L3!");
}

#[test]
fn lrat_valid_verifies_and_corrupted_fails_with_code() {
    let root = lean_root();

    // Unsatisfiable 2-variable CNF: (1 ∨ 2), (1 ∨ -2), (-1 ∨ 2), (-1 ∨ -2)
    let cnf = vec![vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]];
    // Valid LRAT derivation:
    //   5: (1) from clauses 1, 2
    //   6: empty () from clauses 5, 3, 4
    let valid_lrat = "\
c valid minimal UNSAT LRAT proof
5 1 0 1 2 0
6 0 5 3 4 0
";
    let res = verify_lrat_payload(&cnf, valid_lrat, &root)
        .expect("valid LRAT proof should pass Rust + Lean 4 verification");
    assert!(
        res.verified && res.axiom_audit_clean,
        "valid LRAT failed Lean 4 check:\nstderr:\n{}\nsource:\n{}",
        res.stderr,
        res.lean_source
    );

    // MUT-LRAT-CORRUPT: flip hint clause ID
    let corrupt_hint = "5 1 0 1 99 0\n6 0 5 3 4 0\n";
    let err = verify_lrat_payload(&cnf, corrupt_hint, &root).unwrap_err();
    assert!(
        err.contains("E_LEAN_LRAT_INVALID"),
        "expected E_LEAN_LRAT_INVALID, got: {err}"
    );

    // MUT-LRAT-CORRUPT: flip literal (invalid RUP step)
    let corrupt_lit = "5 -1 0 1 2 0\n6 0 5 3 4 0\n";
    let err2 = verify_lrat_payload(&cnf, corrupt_lit, &root).unwrap_err();
    assert!(
        err2.contains("E_LEAN_LRAT_INVALID"),
        "expected E_LEAN_LRAT_INVALID, got: {err2}"
    );

    // MUT-LRAT-CORRUPT: clause ID 0
    let corrupt_id = "0 1 0 1 2 0\n";
    let err3 = emit_lrat_check_lean("BadId", &cnf, corrupt_id).unwrap_err();
    assert!(err3.contains("E_LEAN_LRAT_INVALID"));

    // Empty-CNF fallback is strictly forbidden at L3 (`E_LEAN_LRAT_NO_CNF`).
    let err_empty = verify_lrat_payload(&[], valid_lrat, &root)
        .expect_err("empty CNF MUST be rejected with E_LEAN_LRAT_NO_CNF");
    assert!(
        err_empty.contains("E_LEAN_LRAT_NO_CNF"),
        "expected E_LEAN_LRAT_NO_CNF, got: {err_empty}"
    );
    let err_emit_empty = emit_lrat_check_lean("NoCnf", &[], valid_lrat)
        .expect_err("emit_lrat_check_lean MUST reject empty CNF");
    assert!(
        err_emit_empty.contains("E_LEAN_LRAT_NO_CNF"),
        "expected E_LEAN_LRAT_NO_CNF, got: {err_emit_empty}"
    );
}

#[test]
fn injected_sorry_is_caught_by_axiom_audit() {
    let root = lean_root();
    let bad_lean = "\
import ProofOven.Kernel
theorem sneaky_sorry : True := by sorry
#print axioms sneaky_sorry
";
    let res = verify_lean_source("ProofOven.Cert.SneakySorry", bad_lean, &root)
        .expect("Lean should execute even with sorry");
    assert!(!res.axiom_audit_clean, "sorryAx MUST fail axiom audit!");
    assert!(!res.verified, "certificate with sorryAx MUST NOT be verified!");
    assert!(
        res.axioms_used.iter().any(|a| a == "sorryAx"),
        "expected sorryAx in axioms_used, got: {:?}",
        res.axioms_used
    );
    assert!(
        res.stderr.contains("E_LEAN_AXIOM_AUDIT_FAIL"),
        "expected E_LEAN_AXIOM_AUDIT_FAIL in stderr, got: {}",
        res.stderr
    );

    let custom_ax_lean = "\
import ProofOven.Kernel
axiom unsound_custom_axiom : False
theorem fake_proof : False := unsound_custom_axiom
#print axioms fake_proof
";
    let res_ax = verify_lean_source("ProofOven.Cert.FakeAxiom", custom_ax_lean, &root)
        .expect("Lean should execute custom axiom snippet");
    assert!(!res_ax.axiom_audit_clean);
    assert!(!res_ax.verified);
    assert!(res_ax
        .axioms_used
        .iter()
        .any(|a| a.contains("unsound_custom_axiom")));
    assert!(res_ax.stderr.contains("E_LEAN_AXIOM_AUDIT_FAIL"));
}

#[test]
fn blake3_cache_serves_repeated_verification_fast() {
    let root = lean_root();
    clear_cache();

    let ir = make_ir(Level::L3, vec![make_proto("CacheProto", "1", false, false)], Vec::new());
    let report = make_report(
        "CacheTest",
        SecurityRegime::PerfectIT,
        "0",
        vec![make_hop("G0", "G1", "egg_equiv", "0", HopStatus::Verified, None, "id")],
        0,
        OvenVerdict::Baked,
    );

    let first = verify_with_lean(&ir, &report, &root).expect("first verify should succeed");
    assert!(first.verified && first.axiom_audit_clean);

    let second = verify_with_lean(&ir, &report, &root).expect("cached verify should succeed");
    assert_eq!(second.verified, first.verified);
    assert_eq!(second.axioms_used, first.axioms_used);
    assert_eq!(second.lean_source, first.lean_source);
    assert!(
        second.elapsed_ms <= 5,
        "expected sub-millisecond BLAKE3 cache hit, got {} ms",
        second.elapsed_ms
    );
}

#[test]
fn live_audit_axioms_and_bijection_passes_on_kernel() {
    let root = lean_root();
    let report = audit_axioms_and_bijection(&root).expect("axiom audit should run cleanly");
    assert!(
        report.forbidden_axioms.is_empty(),
        "expected zero forbidden axioms in Lean kernel, got: {:?}",
        report.forbidden_axioms
    );
    assert!(report
        .checked_theorems
        .iter()
        .any(|t| t.contains("Alpha26.encode_decode_id")));
    assert!(report
        .checked_theorems
        .iter()
        .any(|t| t.contains("ResourceGrade.seq_assoc")));
    assert!(report
        .checked_theorems
        .iter()
        .any(|t| t.contains("sim_secure_of_ssp_realizes")));

    let manifest_len = proofoven_rewrite::rule_manifest().len();
    let has_soundness_file = root.join("ProofOven/Metatheory/RewriteSoundness.lean").is_file();
    if manifest_len == 0 || has_soundness_file {
        assert!(
            report.bijection_ok,
            "expected bijection_ok=true (missing={:?}, extra={:?})",
            report.missing_lean_proofs, report.extra_lean_proofs
        );
        assert!(report.passed, "expected axiom audit to pass, got: {report:#?}");
    } else {
        assert!(!report.bijection_ok);
        assert_eq!(report.missing_lean_proofs.len(), manifest_len);
        assert!(report.extra_lean_proofs.is_empty());
        assert!(!report.passed);
    }
}

#[test]
fn helper_unit_checks_bijection_sorry_and_sanitization() {
    let clean_src = "\
-- zero sorry allowed here
/- nested /- comment with sorry -/ still comment -/
theorem xor_cancel_sound : True := trivial
theorem ProofOven.Metatheory.pad_shift_sound : True := trivial
def msg : String := \"not a sorry token\"
";
    let (ids, has_sorry) = extract_soundness_theorems(clean_src);
    assert!(!has_sorry);
    assert!(ids.contains("xor_cancel"));
    assert!(ids.contains("pad_shift"));

    let dirty_src = "theorem bad_sound : False := by sorry\n";
    assert!(contains_sorry_token(dirty_src));
    let (dirty_ids, dirty_sorry) = extract_soundness_theorems(dirty_src);
    assert!(dirty_sorry);
    assert!(dirty_ids.contains("bad"));

    let rust: BTreeSet<String> = ["xor_cancel", "only_rust"]
        .into_iter()
        .map(String::from)
        .collect();
    let (ok, missing, extra) = compute_bijection(&rust, &ids);
    assert!(!ok);
    assert_eq!(missing, vec!["only_rust"]);
    assert_eq!(extra, vec!["pad_shift"]);

    assert_eq!(sanitize_ident("123-foo!bar"), "m_123_foo_bar");
    assert_eq!(sanitize_ident("theorem"), "po_theorem");
    assert_eq!(sanitize_ident("///"), "proof");

    let ir = make_ir(Level::L2, Vec::new(), Vec::new());
    let report = make_report("L2Demo", SecurityRegime::PerfectIT, "0", Vec::new(), 0, OvenVerdict::Baked);
    let src = emit_lean_certificate(&ir, &report);
    assert!(src.contains("rigorLevel          := .L2"));
    assert!(src.contains("schemaVersion = 1 := by rfl"));
}

fn build_php_cnf(pigeons: usize, holes: usize) -> proofoven_solver::CnfFormula {
    let var = |p: usize, h: usize| -> i32 { (p * holes + h + 1) as i32 };
    let mut clauses = Vec::new();
    // Each pigeon goes into at least one hole
    for p in 0..pigeons {
        clauses.push((0..holes).map(|h| var(p, h)).collect());
    }
    // No two pigeons share the same hole
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                clauses.push(vec![-var(p1, h), -var(p2, h)]);
            }
        }
    }
    proofoven_solver::CnfFormula {
        num_vars: pigeons * holes,
        clauses,
    }
}

#[test]
fn live_lean4_kernel_verifies_proofoven_solver_php43_and_qfbv_lrat_proofs() {
    use proofoven_solver::{bitblast, solve_sat, verify_lrat, BvConstraint, BvExpr, SatResult};

    let root = lean_root();

    // 1) Pigeonhole Principle PHP(4, 3): solve with proofoven-solver and verify in live Lean 4.16.0
    let php_cnf = build_php_cnf(4, 3);
    let php_proof = match solve_sat(&php_cnf) {
        SatResult::Unsat(p) => p,
        other => panic!("expected PHP(4,3) to be UNSAT, got {other:?}"),
    };
    verify_lrat(&php_cnf, &php_proof).expect("Rust LRAT checker should accept PHP(4,3) proof");
    assert!(
        !php_proof.steps.is_empty(),
        "PHP(4,3) LRAT proof must contain derivation steps"
    );

    let php_cnf_i64: Vec<Vec<i64>> = php_cnf
        .clauses
        .iter()
        .map(|c| c.iter().map(|&l| l as i64).collect())
        .collect();
    let php_lrat_text = php_proof.to_lrat_text();

    let php_lean = emit_lrat_check_lean("SolverPhp43Lrat", &php_cnf_i64, &php_lrat_text)
        .expect("emit_lrat_check_lean should accept PHP(4,3) LRAT proof");
    let php_res = verify_lean_source("ProofOven.Cert.SolverPhp43Lrat", &php_lean, &root)
        .expect("live Lean 4.16.0 should run on PHP(4,3) LRAT proof");
    assert!(
        php_res.verified && php_res.axiom_audit_clean,
        "live Lean 4.16.0 kernel MUST accept PHP(4,3) LRAT proof!\naxioms: {:?}\nstderr:\n{}",
        php_res.axioms_used,
        php_res.stderr
    );
    assert!(
        !php_res.axioms_used.iter().any(|a| a == "sorryAx"),
        "PHP(4,3) Lean proof must have zero sorry: {:?}",
        php_res.axioms_used
    );
    assert!(php_res
        .lean_source
        .contains("ProofOven.Kernel.Lrat.checkLrat cnfFormula lratSteps"));
    assert!(php_res
        .lean_source
        .contains("ProofOven.Kernel.Lrat.checkLrat_sound"));
    assert!(php_res
        .lean_source
        .contains("ProofOven.Kernel.Lrat.Unsatisfiable cnfFormula"));

    // 2) 8-bit QF_BV `(x xor y) xor y != x`: bitblast, solve, and verify in live Lean 4.16.0
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let xor_xy = BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone()));
    let xor_xy_y = BvExpr::Xor(Box::new(xor_xy), Box::new(y));
    let (bv_cnf, _mapping) =
        bitblast(&[BvConstraint::Ne(xor_xy_y, x)]).expect("8-bit QF_BV bitblast should succeed");
    let bv_proof = match solve_sat(&bv_cnf) {
        SatResult::Unsat(p) => p,
        other => panic!("expected 8-bit QF_BV (x^y)^y != x to be UNSAT, got {other:?}"),
    };
    verify_lrat(&bv_cnf, &bv_proof).expect("Rust LRAT checker should accept QF_BV proof");
    assert!(
        !bv_proof.steps.is_empty(),
        "QF_BV LRAT proof must contain derivation steps"
    );

    let bv_cnf_i64: Vec<Vec<i64>> = bv_cnf
        .clauses
        .iter()
        .map(|c| c.iter().map(|&l| l as i64).collect())
        .collect();
    let bv_lrat_text = bv_proof.to_lrat_text();

    let bv_lean = emit_lrat_check_lean("SolverQfbvXorLrat", &bv_cnf_i64, &bv_lrat_text)
        .expect("emit_lrat_check_lean should accept QF_BV LRAT proof");
    let bv_res = verify_lean_source("ProofOven.Cert.SolverQfbvXorLrat", &bv_lean, &root)
        .expect("live Lean 4.16.0 should run on QF_BV LRAT proof");
    assert!(
        bv_res.verified && bv_res.axiom_audit_clean,
        "live Lean 4.16.0 kernel MUST accept 8-bit QF_BV LRAT proof!\naxioms: {:?}\nstderr:\n{}",
        bv_res.axioms_used,
        bv_res.stderr
    );
    assert!(
        !bv_res.axioms_used.iter().any(|a| a == "sorryAx"),
        "QF_BV Lean proof must have zero sorry: {:?}",
        bv_res.axioms_used
    );

    // 3) Corrupt one hint in the PHP(4,3) LRAT proof -> rejected by BOTH Rust pre-check AND live Lean 4.16.0 kernel
    let mut corrupt_proof = php_proof.clone();
    {
        let first_step = corrupt_proof
            .steps
            .first_mut()
            .expect("PHP(4,3) has at least one step");
        let bad_hint = if first_step.hints.first() == Some(&1) {
            9999
        } else {
            1
        };
        if first_step.hints.is_empty() {
            first_step.hints.push(bad_hint);
        } else {
            first_step.hints[0] = bad_hint;
        }
    }
    let corrupt_err = verify_lrat_payload(&php_cnf_i64, &corrupt_proof.to_lrat_text(), &root)
        .expect_err("verify_lrat_payload must reject corrupted PHP(4,3) LRAT proof");
    assert!(
        corrupt_err.contains("E_LEAN_LRAT_INVALID"),
        "expected E_LEAN_LRAT_INVALID, got: {corrupt_err}"
    );

    // Also mutate the emitted Lean `lratSteps` directly and pipe straight into live `lake env lean`
    // so the Lean 4.16.0 kernel's own `checkLrat` RUP checker rejects the corrupted hint!
    let first_orig = &php_proof.steps[0];
    let orig_hints_str = format!(
        "[{}]",
        first_orig
            .hints
            .iter()
            .map(|h| h.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let mut bad_hints = first_orig.hints.clone();
    bad_hints[0] = if bad_hints[0] == 1 { 2 } else { 1 };
    let bad_hints_str = format!(
        "[{}]",
        bad_hints
            .iter()
            .map(|h| h.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let corrupt_lean_src = php_lean.replacen(&orig_hints_str, &bad_hints_str, 1);
    assert_ne!(
        corrupt_lean_src, php_lean,
        "test setup must mutate at least one hint in emitted Lean lratSteps"
    );
    let corrupt_lean_res =
        verify_lean_source("ProofOven.Cert.CorruptedPhp43Lrat", &corrupt_lean_src, &root)
            .expect("live Lean 4.16.0 should run on corrupted LRAT Lean module");
    assert!(
        !corrupt_lean_res.verified,
        "live Lean 4.16.0 kernel MUST reject corrupted PHP(4,3) LRAT proof!"
    );
    assert!(
        !corrupt_lean_res.stderr.is_empty(),
        "expected Lean 4 kernel error diagnostic on corrupted LRAT proof"
    );
}

#[test]
fn live_hop_proof_deep_rewrite_and_exact_rat_bound_positive_and_negative() {
    let root = lean_root();

    // Positive: deep-embedded CryptoStep trace citing registered rules from the 33-rule manifest
    // + exact rational loss accumulation (1/4 + 1/4 = 1/2 ≤ 1/2).
    let ir = make_ir(
        Level::L3,
        vec![make_proto("DeepHopProto", "1", false, false)],
        Vec::new(),
    );
    let valid_report = make_report(
        "DeepHopValid",
        SecurityRegime::Computational,
        "1/2 + 2 * Adv_DDH",
        vec![
            make_hop(
                "G0",
                "G1",
                "egg_equiv",
                "0",
                HopStatus::Verified,
                Some(RewriteProofTrace {
                    lhs: "(xor (xor a b) b)".to_string(),
                    rhs: "a".to_string(),
                    steps: vec![RewriteStep {
                        rule_id: "rw_xor_cancel_right".to_string(),
                        direction: "forward".to_string(),
                        before: "(xor (xor a b) b)".to_string(),
                        after: "a".to_string(),
                    }],
                    used_rules: vec!["rw_xor_cancel_right".to_string()],
                    replayed_valid: true,
                }),
                "deep-embedded xor cancellation",
            ),
            make_hop(
                "G1",
                "G2",
                "bad_event",
                "1/4",
                HopStatus::Verified,
                None,
                "collision_bad_1",
            ),
            make_hop(
                "G2",
                "G3",
                "statistical",
                "1/4",
                HopStatus::Verified,
                None,
                "tvd_smoothing",
            ),
            make_hop(
                "G3",
                "G4",
                "assumption_reduction:DDH",
                "2 * Adv_DDH",
                HopStatus::Verified,
                None,
                "ddh reduction",
            ),
        ],
        0,
        OvenVerdict::Baked,
    );

    let ok_res = verify_with_lean(&ir, &valid_report, &root)
        .expect("Lean invocation should succeed on valid deep HopProof");
    assert!(
        ok_res.verified && ok_res.axiom_audit_clean,
        "valid HopProof with 33-rule CryptoStep + exact RatBound MUST verify!\nstderr:\n{}\nsource:\n{}",
        ok_res.stderr,
        ok_res.lean_source
    );
    assert!(ok_res.lean_source.contains(".cryptoExprEquiv"));
    assert!(ok_res.lean_source.contains("checkCryptoExprHopChain"));
    assert!(ok_res.lean_source.contains("rw_xor_cancel_right"));
    assert!(ok_res.lean_source.contains("hop_chain_bound_sound"));

    // Negative 1: Exact rational sum exceeds claimed bound (1/3 + 1/3 = 2/3 > 1/2).
    let bad_rat_report = make_report(
        "OverBudgetRat",
        SecurityRegime::StatisticalIT,
        "1/2",
        vec![
            make_hop("G0", "G1", "bad_event", "1/3", HopStatus::Verified, None, "bad_a"),
            make_hop("G1", "G2", "statistical", "1/3", HopStatus::Verified, None, "stat_b"),
        ],
        0,
        OvenVerdict::Baked,
    );
    let bad_rat_res = verify_with_lean(&ir, &bad_rat_report, &root)
        .expect("Lean should execute on over-budget rational HopProof");
    assert!(
        !bad_rat_res.verified,
        "Lean 4 kernel MUST reject HopProof where 1/3 + 1/3 > 1/2!\nsource:\n{}",
        bad_rat_res.lean_source
    );

    // Negative 2: Symbolic advantage sum exceeds claimed bound (Adv_DDH + Adv_PRF > Adv_DDH).
    let bad_sym_report = make_report(
        "OverBudgetSym",
        SecurityRegime::Computational,
        "Adv_DDH",
        vec![
            make_hop(
                "G0",
                "G1",
                "assumption_reduction:DDH",
                "Adv_DDH",
                HopStatus::Verified,
                None,
                "ddh step",
            ),
            make_hop(
                "G1",
                "G2",
                "assumption_reduction:PRF",
                "Adv_PRF",
                HopStatus::Verified,
                None,
                "prf step missing from claimed bound",
            ),
        ],
        0,
        OvenVerdict::Baked,
    );
    let bad_sym_res = verify_with_lean(&ir, &bad_sym_report, &root)
        .expect("Lean should execute on over-budget symbolic HopProof");
    assert!(
        !bad_sym_res.verified,
        "Lean 4 kernel MUST reject HopProof where Adv_DDH + Adv_PRF > Adv_DDH!\nsource:\n{}",
        bad_sym_res.lean_source
    );

    // Negative 3: Unregistered / bogus rewrite rule in CryptoStep trace is rejected by live Lean 4.
    let bad_rule_report = make_report(
        "BogusRuleTrace",
        SecurityRegime::PerfectIT,
        "0",
        vec![make_hop(
            "G0",
            "G1",
            "egg_equiv",
            "0",
            HopStatus::Verified,
            Some(RewriteProofTrace {
                lhs: "a".to_string(),
                rhs: "b".to_string(),
                steps: vec![RewriteStep {
                    rule_id: "rw_fake_unsound_magic".to_string(),
                    direction: "forward".to_string(),
                    before: "a".to_string(),
                    after: "b".to_string(),
                }],
                used_rules: vec!["rw_fake_unsound_magic".to_string()],
                replayed_valid: false,
            }),
            "bogus rewrite rule",
        )],
        0,
        OvenVerdict::Baked,
    );
    let bad_rule_res = verify_with_lean(&ir, &bad_rule_report, &root)
        .expect("Lean should execute on bogus rewrite rule trace");
    assert!(
        !bad_rule_res.verified,
        "Lean 4 kernel MUST reject unregistered rewrite rule in CryptoStep trace!"
    );
}

#[test]
fn live_lean4_rejects_bogus_pkg_equiv_and_finspmf_and_verifies_kernel_soundness() {
    let root = lean_root();

    // Negative (d): Bogus `PkgEquiv` with matching `init` (`initEq := rfl`) and state bijection,
    // but NON-COMMUTING `handler` (one returns `true`, the other returns `false`), MUST fail to typecheck!
    let bogus_pkg_equiv = r#"
import ProofOven.Metatheory.RewriteSoundness

open ProofOven.Kernel
open ProofOven.Metatheory.RewriteSoundness

def pkgTrue : StatePkg EmptyIface DecisionIface where
  State   := Unit
  init    := ()
  handler := fun _ _ => .ret true

def pkgFalse : StatePkg EmptyIface DecisionIface where
  State   := Unit
  init    := ()
  handler := fun _ _ => .ret false

def bogusEquiv : PkgEquiv pkgTrue pkgFalse where
  toState     := id
  invState    := id
  leftInv     := fun _ => rfl
  rightInv    := fun _ => rfl
  initEq      := rfl
  handlerComm := fun _ _ _ => rfl
"#;
    let bogus_res = verify_lean_source("ProofOven.Cert.BogusPkgEquiv", bogus_pkg_equiv, &root)
        .expect("Lean should run on bogus PkgEquiv snippet");
    assert!(
        !bogus_res.verified,
        "Lean 4 MUST reject bogus PkgEquiv with non-commuting handler!\nstderr:\n{}",
        bogus_res.stderr
    );

    // Negative: Bogus `FinSPMF` whose total weight exceeds `denom` (3 > 2) MUST fail to typecheck!
    let bogus_spmf = r#"
import ProofOven.Kernel.StatePkg
open ProofOven.Kernel

def bogusDist : FinSPMF Bool where
  support     := [(true, 2), (false, 1)]
  denom       := 2
  denomPos    := by decide
  mass_le_one := by decide
"#;
    let spmf_res = verify_lean_source("ProofOven.Cert.BogusFinSPMF", bogus_spmf, &root)
        .expect("Lean should run on bogus FinSPMF snippet");
    assert!(
        !spmf_res.verified,
        "Lean 4 MUST reject FinSPMF violating mass_le_one (3 > 2)!"
    );

    // Positive: Live Lean 4 verifies heterogeneous-denominator `prhl_seq_het` (denominators 2 vs 3),
    // `OracleCompBridge.maxQueries` counting queries inside `.sample` continuations, and clean axioms!
    let positive_kernel_check = r#"
import ProofOven.Kernel
import ProofOven.Interop

open ProofOven.Kernel
open ProofOven.Interop

def coin : FinSPMF Bool :=
  FinSPMF.uniform [true, false] (by decide)

def hetCont : Bool → FinSPMF Nat
  | true  => FinSPMF.uniform [0, 1] (by decide)
  | false => FinSPMF.uniform [0, 1, 2] (by decide)

theorem het_seq_refl : Coupling Eq (FinSPMF.bind coin hetCont) (FinSPMF.bind coin hetCont) :=
  prhl_seq_het (prhl_refl coin) (fun a b h => by subst h; exact prhl_refl (hetCont a))

def sampleThenQuery : GradedComp DecisionIface Unit Bool :=
  .sample (FinSPMF.pure ()) (fun _ => .query () () (fun r => .ret r))

theorem sample_query_counted :
    OracleCompBridge.maxQueries [()] (fun _ => [true, false]) sampleThenQuery = 1 := by
  decide

#print axioms het_seq_refl
#print axioms sample_query_counted
#print axioms OracleCompBridge.maxQueries_sound
#print axioms QueryBound.sample_query_not_zero
"#;
    let pos_res = verify_lean_source(
        "ProofOven.Cert.KernelSoundnessChecks",
        positive_kernel_check,
        &root,
    )
    .expect("Lean should run on positive kernel soundness check");
    assert!(
        pos_res.verified && pos_res.axiom_audit_clean,
        "positive kernel soundness checks MUST pass Lean 4!\nstderr:\n{}\naxioms: {:?}",
        pos_res.stderr,
        pos_res.axioms_used
    );
}

#[test]
fn live_lean4_structured_hop_evidence_positive_and_negative_tamper_tests() {
    let root = lean_root();

    // (a) Positive: emit and verify structured BadEventEvidence, StatisticalEvidence,
    // ReductionEvidence, QromO2hEvidence, and hybridLift wrapping structured evidence.
    let ir = make_ir(
        Level::L3,
        vec![make_proto("StructuredEvidenceProto", "2", true, true)],
        vec![TheoremItem {
            name: "StructuredEvidenceAll".to_string(),
            claim: Some("game_indist".to_string()),
            bound: Some("1/4 + 1/8 + 2 * Adv_DDH + 1/16 + q * Adv_MLWE".to_string()),
            assuming: vec!["DDH".to_string(), "MLWE".to_string()],
            requires: Vec::new(),
            threat: None,
            hop_count: 5,
            admit_count: 0,
            span: Span::default(),
        }],
    );
    let report = make_report(
        "StructuredEvidenceAll",
        SecurityRegime::Computational,
        "1/4 + 1/8 + 2 * Adv_DDH + 1/16 + q * Adv_MLWE",
        vec![
            make_hop(
                "G0",
                "G1",
                "bad_event",
                "1/4",
                HopStatus::Verified,
                None,
                "bad_nonce_collision",
            ),
            make_hop(
                "G1",
                "G2",
                "statistical_lhl",
                "1/8",
                HopStatus::Verified,
                None,
                "leftover hash lemma extraction",
            ),
            make_hop(
                "G2",
                "G3",
                "assumption_reduction:DDH",
                "2 * Adv_DDH",
                HopStatus::Verified,
                None,
                "ddh reduction step",
            ),
            make_hop(
                "G3",
                "G4",
                "qrom_o2h",
                "1/16",
                HopStatus::Verified,
                None,
                "semi_classical O2H with 4 queries",
            ),
            make_hop(
                "G4",
                "G5",
                "hybrid_lift:MLWE",
                "q * Adv_MLWE",
                HopStatus::Verified,
                None,
                "q-hybrid MLWE lift",
            ),
        ],
        0,
        OvenVerdict::Baked,
    );

    let res = verify_with_lean(&ir, &report, &root)
        .expect("Lean 4.16.0 should verify structured HopEvidence certificate");
    assert!(
        res.verified && res.axiom_audit_clean,
        "structured HopEvidence certificate MUST verify with clean axioms!\nstderr:\n{}\nsource:\n{}",
        res.stderr,
        res.lean_source
    );
    assert!(res.lean_source.contains("badFlag := \"bad_nonce_collision\""));
    assert!(res.lean_source.contains("identicalOutside := true"));
    assert!(res.lean_source.contains("prBadBound :="));
    assert!(res.lean_source.contains("method := .leftoverHashLemma"));
    assert!(res.lean_source.contains("distanceMax :="));
    assert!(res.lean_source.contains("assumptionName := \"DDH\""));
    assert!(res.lean_source.contains("adversaryName := \"B_DDH\""));
    assert!(res.lean_source.contains("advantageFactor := (NonNegRat.ofNat 2)"));
    assert!(res.lean_source.contains("reductionLossTerm :="));
    assert!(res.lean_source.contains("variant := .semiClassicalO2h"));
    assert!(res.lean_source.contains("queryCount := 4"));
    assert!(res.lean_source.contains("extractBound :="));

    // (b) Live Lean 4.16.0 verification of all structured soundness theorems AND
    // positive/negative `checkHopChain` & `checkHopChainWithAssumptions` cases.
    let soundness_and_negatives = r#"
import ProofOven.Kernel

open ProofOven.Kernel

namespace ProofOven.Cert.StructuredEvidenceKernelTests

def hopBad : HopProof := {
  fromGame := "G0", toGame := "G1",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 4),
  evidence := .badEvent {
    badFlag          := "bad_collision",
    identicalOutside := true,
    prBadBound       := RatBound.ofRat (NonNegRat.mkPos 1 4)
  }
}

def hopStat : HopProof := {
  fromGame := "G1", toGame := "G2",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 8),
  evidence := .statistical {
    method      := .leftoverHashLemma,
    distanceMax := RatBound.ofRat (NonNegRat.mkPos 1 8),
    detail      := "LHL entropy extraction"
  }
}

def hopRed : HopProof := {
  fromGame := "G2", toGame := "G3",
  loss     := RatBound.ofTerm "Adv_DDH" (NonNegRat.ofNat 2),
  evidence := .assumptionReduction {
    assumptionName    := "DDH",
    adversaryName     := "B_DDH",
    advantageFactor   := NonNegRat.ofNat 2,
    reductionLossTerm := RatBound.ofTerm "Adv_DDH" (NonNegRat.ofNat 2)
  }
}

def hopO2h : HopProof := {
  fromGame := "G3", toGame := "G4",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 16),
  evidence := .qromO2h {
    variant      := .semiClassicalO2h,
    queryCount   := 4,
    extractBound := RatBound.ofRat (NonNegRat.mkPos 1 16),
    detail       := "semi-classical O2H"
  }
}

def validChain : List HopProof := [hopBad, hopStat, hopRed, hopO2h]

def claimedBound : RatBound := {
  constPart := NonNegRat.mkPos 7 16,
  symTerms  := [("Adv_DDH", NonNegRat.ofNat 2)]
}

theorem valid_chain_ok : checkHopChain validChain claimedBound = true := by decide

theorem valid_chain_with_assumps_ok :
    checkHopChainWithAssumptions ["DDH", "PRF"] validChain claimedBound = true := by decide

theorem bad_sound :
    true = true ∧ RatBound.ofRat (NonNegRat.mkPos 1 4) ≤ hopBad.loss :=
  hop_chain_bad_event_sound validChain claimedBound valid_chain_ok
    hopBad (by decide)
    { badFlag := "bad_collision", identicalOutside := true, prBadBound := RatBound.ofRat (NonNegRat.mkPos 1 4) }
    rfl

theorem stat_sound :
    RatBound.ofRat (NonNegRat.mkPos 1 8) ≤ hopStat.loss :=
  hop_chain_statistical_sound validChain claimedBound valid_chain_ok
    hopStat (by decide)
    { method := .leftoverHashLemma, distanceMax := RatBound.ofRat (NonNegRat.mkPos 1 8), detail := "LHL entropy extraction" }
    rfl

theorem red_sound :
    (NonNegRat.ofNat 2).num > 0 ∧ RatBound.ofTerm "Adv_DDH" (NonNegRat.ofNat 2) ≤ hopRed.loss :=
  hop_chain_reduction_sound validChain claimedBound valid_chain_ok
    hopRed (by decide)
    { assumptionName := "DDH", adversaryName := "B_DDH", advantageFactor := NonNegRat.ofNat 2, reductionLossTerm := RatBound.ofTerm "Adv_DDH" (NonNegRat.ofNat 2) }
    rfl

theorem o2h_sound :
    4 > 0 ∧ RatBound.ofRat (NonNegRat.mkPos 1 16) ≤ hopO2h.loss :=
  hop_chain_qrom_o2h_sound validChain claimedBound valid_chain_ok
    hopO2h (by decide)
    { variant := .semiClassicalO2h, queryCount := 4, extractBound := RatBound.ofRat (NonNegRat.mkPos 1 16), detail := "semi-classical O2H" }
    rfl

theorem assumps_declared_sound :
    "DDH" ∈ ["DDH", "PRF"] :=
  hop_chain_reduction_assumption_mem ["DDH", "PRF"] validChain claimedBound
    (by decide) valid_chain_with_assumps_ok
    hopRed (by decide)
    { assumptionName := "DDH", adversaryName := "B_DDH", advantageFactor := NonNegRat.ofNat 2, reductionLossTerm := RatBound.ofTerm "Adv_DDH" (NonNegRat.ofNat 2) }
    rfl

-- Negative tamper 1: identicalOutside := false MUST be rejected
def tamperIdenticalFalse : List HopProof := [{
  fromGame := "G0", toGame := "G1",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 4),
  evidence := .badEvent {
    badFlag          := "bad_collision",
    identicalOutside := false,
    prBadBound       := RatBound.ofRat (NonNegRat.mkPos 1 4)
  }
}]
theorem reject_identical_false :
    checkHopChain tamperIdenticalFalse (RatBound.ofRat (NonNegRat.mkPos 1 4)) = false := by decide

-- Negative tamper 2: prBadBound > hop.loss (1/2 > 1/4) MUST be rejected
def tamperPrBadExceeds : List HopProof := [{
  fromGame := "G0", toGame := "G1",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 4),
  evidence := .badEvent {
    badFlag          := "bad_collision",
    identicalOutside := true,
    prBadBound       := RatBound.ofRat (NonNegRat.mkPos 1 2)
  }
}]
theorem reject_pr_bad_exceeds :
    checkHopChain tamperPrBadExceeds (RatBound.ofRat (NonNegRat.mkPos 1 2)) = false := by decide

-- Negative tamper 3: queryCount := 0 in QromO2hEvidence MUST be rejected
def tamperZeroQueries : List HopProof := [{
  fromGame := "G0", toGame := "G1",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 16),
  evidence := .qromO2h {
    variant      := .standardO2h,
    queryCount   := 0,
    extractBound := RatBound.ofRat (NonNegRat.mkPos 1 16),
    detail       := "zero query tamper"
  }
}]
theorem reject_zero_queries :
    checkHopChain tamperZeroQueries (RatBound.ofRat (NonNegRat.mkPos 1 16)) = false := by decide

-- Negative tamper 4: advantageFactor := 0 in ReductionEvidence MUST be rejected
def tamperZeroFactor : List HopProof := [{
  fromGame := "G0", toGame := "G1",
  loss     := RatBound.ofTerm "Adv_DDH" NonNegRat.one,
  evidence := .assumptionReduction {
    assumptionName    := "DDH",
    adversaryName     := "B_DDH",
    advantageFactor   := NonNegRat.zero,
    reductionLossTerm := RatBound.ofTerm "Adv_DDH" NonNegRat.one
  }
}]
theorem reject_zero_factor :
    checkHopChain tamperZeroFactor (RatBound.ofTerm "Adv_DDH" NonNegRat.one) = false := by decide

-- Negative tamper 5: undeclared assumption in checkHopChainWithAssumptions MUST be rejected
theorem reject_undeclared_assumption :
    checkHopChainWithAssumptions ["PRF"] validChain claimedBound = false := by decide

-- Negative tamper 6: undeclared assumption nested inside hybridLift MUST be rejected
def hybridUndeclared : List HopProof := [{
  fromGame := "G0", toGame := "G1",
  loss     := RatBound.ofTerm "Adv_MLWE" NonNegRat.one,
  evidence := .hybridLift "q" (.assumptionReduction {
    assumptionName    := "MLWE",
    adversaryName     := "B_MLWE",
    advantageFactor   := NonNegRat.one,
    reductionLossTerm := RatBound.ofTerm "Adv_MLWE" NonNegRat.one
  })
}]
theorem reject_hybrid_undeclared :
    checkHopChainWithAssumptions ["DDH"] hybridUndeclared (RatBound.ofTerm "Adv_MLWE" NonNegRat.one) = false := by decide

#print axioms valid_chain_ok
#print axioms bad_sound
#print axioms stat_sound
#print axioms red_sound
#print axioms o2h_sound
#print axioms assumps_declared_sound
#print axioms reject_identical_false
#print axioms reject_pr_bad_exceeds
#print axioms reject_zero_queries
#print axioms reject_zero_factor
#print axioms reject_undeclared_assumption
#print axioms reject_hybrid_undeclared

end ProofOven.Cert.StructuredEvidenceKernelTests
"#;
    let kernel_res = verify_lean_source(
        "ProofOven.Cert.StructuredEvidenceKernelTests",
        soundness_and_negatives,
        &root,
    )
    .expect("Lean 4.16.0 should run structured evidence kernel soundness & tamper tests");
    assert!(
        kernel_res.verified && kernel_res.axiom_audit_clean,
        "structured evidence kernel tests MUST pass with clean axioms!\nstderr:\n{}\naxioms: {:?}",
        kernel_res.stderr,
        kernel_res.axioms_used
    );

    // (c) Direct tamper mutation on emitted certificate: flip `identicalOutside := true`
    // to `identicalOutside := false` -> Lean 4.16.0 kernel MUST reject `by decide`!
    let tampered_src = res
        .lean_source
        .replacen("identicalOutside := true", "identicalOutside := false", 1);
    assert_ne!(tampered_src, res.lean_source);
    let tamper_res = verify_lean_source(
        "ProofOven.Cert.TamperedIdenticalOutside",
        &tampered_src,
        &root,
    )
    .expect("Lean 4.16.0 should run on tampered identicalOutside certificate");
    assert!(
        !tamper_res.verified,
        "Lean 4.16.0 kernel MUST reject tampered identicalOutside := false!"
    );
}

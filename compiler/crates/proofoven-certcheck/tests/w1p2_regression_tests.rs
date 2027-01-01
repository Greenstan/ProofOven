//! Wave W1 Pass-2 Track 1 regression tests (`W1-P2-01` .. `W1-P2-14`) for `proofoven-certcheck`.

use proofoven_certcheck::core_v3::{
    check_cert_v3, check_ddh_shared_reduction, CoreExpr, CoreStmt, ProofCertificateV3,
    CORE_V3_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3, CCMethod, CCScheme, CCKind, CDomain, CExpr, CorrectProof,
    ProofCertificateV3Correct, CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_mac::{
    canonical_prf_tag_expr, canonical_prf_verify_expr, check_mac_cert_v3, emit_lean_v3_mac_module,
    ProofCertificateV3Mac, CORE_V3_MAC_KIND, CORE_V3_MAC_SCHEMA_VERSION,
};
use proofoven_certcheck::{
    apply_prhl_step, apply_rule_root, canonical_assumption_games, canonical_rule_table,
    check_certificate, check_certificate_v2, check_certificate_with_source_binding,
    lookup_rule_ref, replay_prhl_steps, CheckLimits, CryptoBinOp, CryptoConst, CryptoExpr,
    Domain, GameIr, GameStmt, HopEvidence, HopEvidenceV2, HopProof, HopProofV2, NonNegRat,
    PrhlStep, ProofCertificateV1, ProofCertificateV2, RatBound, ReductionEvidence, RewriteDir,
    RigorLevel, VerifiedSourceBinding,
};
use std::collections::{BTreeMap, BTreeSet};

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn v(s: &str) -> CryptoExpr {
    CryptoExpr::Var(s.to_string())
}

// ============================================================================
// W1-P2-01: check_ddh_shared_reduction in CoreV3
// ============================================================================

#[test]
fn w1_p2_01_decoupled_ddh_real_and_ideal_rejected() {
    let real_game = vec![CoreStmt::ReturnBool {
        expr: CoreExpr::BoolLit(true),
    }];
    let ddh_real = vec![CoreStmt::ReturnBool {
        expr: CoreExpr::BoolLit(true),
    }];
    let ddh_ideal = vec![
        CoreStmt::SampleBool {
            var: "out".to_string(),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::ReturnBool {
            expr: CoreExpr::EqBool(
                Box::new(CoreExpr::Var("out".to_string())),
                Box::new(CoreExpr::Var("b".to_string())),
            ),
        },
    ];
    assert!(!check_ddh_shared_reduction(&ddh_real, &ddh_ideal));

    let mut cert = ProofCertificateV3 {
        schema_version: CORE_V3_SCHEMA_VERSION,
        theorem_name: "forged_ddh".to_string(),
        scheme_name: "Broken".to_string(),
        notion_name: "IND_CPA".to_string(),
        assumption_name: "DDH".to_string(),
        reduction_name: "R".to_string(),
        trusted_instance: None,
        cost_summary: "trivial".to_string(),
        core_blake3: String::new(),
        real_game,
        ddh_real_composed: ddh_real,
        ddh_ideal_composed: ddh_ideal,
        real_steps: vec![],
        ideal_steps: vec![],
    };
    cert.seal_core_blake3();
    let res = check_cert_v3(&cert);
    assert!(!res.accepted, "decoupled DDH real/ideal must be rejected");
    assert!(
        res.error
            .as_deref()
            .unwrap_or("")
            .contains("check_ddh_shared_reduction"),
        "unexpected error: {:?}",
        res.error
    );
}

// ============================================================================
// W1-P2-03: MapRange limit must reject verification, NEVER return CVal::Err
// ============================================================================

#[test]
fn w1_p2_03_map_range_limit_exceeded_rejects_even_under_eq_err() {
    // Forged decrypt: if (MapRange("i", 10001, 0) == Err) then m else 0
    // Previously MapRange > 10_000 returned CVal::Err, so Eq(..., Err) became Bool(true)!
    let forged_cond = CExpr::Eq(
        Box::new(CExpr::MapRange {
            var: "i".into(),
            bound: Box::new(CExpr::NatLit(10_001)),
            body: Box::new(CExpr::NatLit(0)),
        }),
        Box::new(CExpr::Err),
    );
    let scheme = CCScheme {
        scheme_name: "MapRangeForge".into(),
        kind: CCKind::SymEnc,
        key_domain: CDomain::Nat(2),
        msg_domain: CDomain::Nat(2),
        encrypt: CCMethod {
            params: vec!["m".into(), "k".into()],
            body: CExpr::Ite(
                Box::new(forged_cond),
                Box::new(CExpr::Var("m".into())),
                Box::new(CExpr::NatLit(0)),
            ),
            precondition: None,
        },
        decrypt: CCMethod {
            params: vec!["c".into(), "k".into()],
            body: CExpr::Var("c".into()),
            precondition: None,
        },
    };
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "MapRangeForge_correct".into(),
        scheme_name: "MapRangeForge".into(),
        scheme_kind: "SymEnc".into(),
        core_blake3: String::new(),
        core: scheme,
        proof: CorrectProof::Exhaustive,
    };
    cert.seal_core_blake3();
    let res = check_correct_cert_v3(&cert);
    assert!(
        !res.accepted,
        "MapRange exceeding MAX_CORRECT_LIST_LEN must reject unconditionally, never forge CVal::Err"
    );
}

// ============================================================================
// W1-P2-04: expr_has_shift domain bound check parity with CoreV3Correct.lean
// ============================================================================

#[test]
fn w1_p2_04_shl_escaping_msg_domain_rejected_in_exhaustive_check() {
    // Shl(m, 1) over Nat(4) produces 4 and 6 (outside Nat(4)), even though Shr(c, 1) == m!
    let scheme = CCScheme {
        scheme_name: "ShiftEscape".into(),
        kind: CCKind::SymEnc,
        key_domain: CDomain::Nat(2),
        msg_domain: CDomain::Nat(4),
        encrypt: CCMethod {
            params: vec!["m".into(), "k".into()],
            body: CExpr::Shl(Box::new(CExpr::Var("m".into())), Box::new(CExpr::NatLit(1))),
            precondition: None,
        },
        decrypt: CCMethod {
            params: vec!["c".into(), "k".into()],
            body: CExpr::Shr(Box::new(CExpr::Var("c".into())), Box::new(CExpr::NatLit(1))),
            precondition: None,
        },
    };
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "ShiftEscape_correct".into(),
        scheme_name: "ShiftEscape".into(),
        scheme_kind: "SymEnc".into(),
        core_blake3: String::new(),
        core: scheme,
        proof: CorrectProof::Exhaustive,
    };
    cert.seal_core_blake3();
    let res = check_correct_cert_v3(&cert);
    assert!(
        !res.accepted,
        "Shl(m, 1) escaping Nat(4) must be rejected identically to CoreV3Correct.lean"
    );
}

// ============================================================================
// W1-P2-05: CoreV3Correct metadata consistency (scheme_kind vs core.kind)
// ============================================================================

#[test]
fn w1_p2_05_correct_cert_rejects_mismatched_scheme_kind() {
    let scheme = CCScheme {
        scheme_name: "XorSym".into(),
        kind: CCKind::SymEnc,
        key_domain: CDomain::Nat(4),
        msg_domain: CDomain::Nat(4),
        encrypt: CCMethod {
            params: vec!["m".into(), "k".into()],
            body: CExpr::Xor(Box::new(CExpr::Var("m".into())), Box::new(CExpr::Var("k".into()))),
            precondition: None,
        },
        decrypt: CCMethod {
            params: vec!["c".into(), "k".into()],
            body: CExpr::Xor(Box::new(CExpr::Var("c".into())), Box::new(CExpr::Var("k".into()))),
            precondition: None,
        },
    };
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "XorSym_correct".into(),
        scheme_name: "XorSym".into(),
        scheme_kind: "BlockCipher".into(), // mismatches core.kind == SymEnc!
        core_blake3: String::new(),
        core: scheme,
        proof: CorrectProof::XorScalar,
    };
    cert.seal_core_blake3();
    let res = check_correct_cert_v3(&cert);
    assert!(!res.accepted, "mismatched scheme_kind must be rejected");
}

// ============================================================================
// W1-P2-06: CoreV3Mac metadata & numeric sanitization
// ============================================================================

fn valid_mac_cert() -> ProofCertificateV3Mac {
    let mut cert = ProofCertificateV3Mac {
        schema_version: CORE_V3_MAC_SCHEMA_VERSION,
        kind: CORE_V3_MAC_KIND.into(),
        theorem_name: "mac_euf".into(),
        scheme_name: "PrfMac".into(),
        notion_name: "EUF_CMA".into(),
        assumption_name: "PRF(F)".into(),
        reduction_name: "R_mac".into(),
        tag_expr: canonical_prf_tag_expr(),
        verify_expr: canonical_prf_verify_expr(),
        checks_fresh_msg: true,
        tag_bits: 128,
        q_t: 10,
        q_v: 1,
        claimed_guess_num: "1".into(),
        claimed_guess_den: "1".into(),
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

#[test]
fn w1_p2_06_mac_metadata_and_lean_numeric_sanitization() {
    assert!(check_mac_cert_v3(&valid_mac_cert()).accepted);

    let mut bad_notion = valid_mac_cert();
    bad_notion.notion_name = "IND_CCA2".into();
    bad_notion.seal_core_blake3();
    assert!(!check_mac_cert_v3(&bad_notion).accepted);

    let mut bad_assump = valid_mac_cert();
    bad_assump.assumption_name = "NONE".into();
    bad_assump.seal_core_blake3();
    assert!(!check_mac_cert_v3(&bad_assump).accepted);

    // Direct Lean emitter call with malicious non-digit claimed_guess_num/den must NOT inject syntax!
    let mut injected = valid_mac_cert();
    injected.claimed_guess_num = "1, coreDigest := \"\" }\naxiom pwned : False\ndef _x := {".into();
    injected.claimed_guess_den = "1 -/ axiom pwned2 : False /-".into();
    let lean = emit_lean_v3_mac_module(&injected);
    assert!(!lean.contains("axiom pwned"));
    assert!(!lean.contains("axiom pwned2"));
    assert!(lean.contains("claimedGuessNum := 0,"));
    assert!(lean.contains("claimedGuessDen := 0,"));
}

// ============================================================================
// W1-P2-08: rw_effect_sample_swap variable-meta freshness guard
// ============================================================================

#[test]
fn w1_p2_08_effect_sample_swap_checks_actual_bound_var_names() {
    let rule = lookup_rule_ref("rw_effect_sample_swap").expect("rule exists");

    // 1. Same bound variable name `a` for both `x` and `y` -> REJECT
    let same_var = CryptoExpr::App(
        "effect_bind".into(),
        vec![
            v("a"),
            v("e"),
            CryptoExpr::App("sample".into(), vec![v("a"), v("D"), v("b")]),
        ],
    );
    assert_eq!(apply_rule_root(rule, RewriteDir::Forward, &same_var), None);

    // 2. Non-var binder for `x` -> REJECT
    let non_var = CryptoExpr::App(
        "effect_bind".into(),
        vec![
            v("y0"),
            v("e"),
            CryptoExpr::App(
                "sample".into(),
                vec![CryptoExpr::Const(CryptoConst::Zero), v("D"), v("b")],
            ),
        ],
    );
    assert_eq!(apply_rule_root(rule, RewriteDir::Forward, &non_var), None);

    // 3. `vx` (`x0`) occurs free in `e` -> REJECT
    let x_free_in_e = CryptoExpr::App(
        "effect_bind".into(),
        vec![
            v("y0"),
            CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(v("x0")), Box::new(v("k"))),
            CryptoExpr::App("sample".into(), vec![v("x0"), v("D"), v("b")]),
        ],
    );
    assert_eq!(
        apply_rule_root(rule, RewriteDir::Forward, &x_free_in_e),
        None
    );

    // 4. `vy` (`y0`) occurs free in `D` -> REJECT
    let y_free_in_d = CryptoExpr::App(
        "effect_bind".into(),
        vec![
            v("y0"),
            v("e"),
            CryptoExpr::App("sample".into(), vec![v("x0"), v("y0"), v("b")]),
        ],
    );
    assert_eq!(
        apply_rule_root(rule, RewriteDir::Forward, &y_free_in_d),
        None
    );

    // 5. Distinct vars `x0`, `y0` with `x0 ∉ fv(e)` and `y0 ∉ fv(D)` -> ACCEPT
    let valid = CryptoExpr::App(
        "effect_bind".into(),
        vec![
            v("y0"),
            v("e"),
            CryptoExpr::App("sample".into(), vec![v("x0"), v("D"), v("b")]),
        ],
    );
    assert!(apply_rule_root(rule, RewriteDir::Forward, &valid).is_some());
}

// ============================================================================
// W1-P2-09: Automated 153-rule audit for pureMeta on ALL non-linear metavars
// ============================================================================

fn count_free_metavar_occurrences(
    pat: &CryptoExpr,
    bound: &mut BTreeSet<String>,
    counts: &mut BTreeMap<String, usize>,
) {
    match pat {
        CryptoExpr::Var(x) => {
            if !bound.contains(x) {
                *counts.entry(x.clone()).or_insert(0) += 1;
            }
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => count_free_metavar_occurrences(e, bound, counts),
        CryptoExpr::BinOp(_, l, r) => {
            count_free_metavar_occurrences(l, bound, counts);
            count_free_metavar_occurrences(r, bound, counts);
        }
        CryptoExpr::LetBind(x, r, b) => {
            count_free_metavar_occurrences(r, bound, counts);
            let inserted = bound.insert(x.clone());
            count_free_metavar_occurrences(b, bound, counts);
            if inserted {
                bound.remove(x);
            }
        }
        CryptoExpr::Sample(x, _, b) => {
            let inserted = bound.insert(x.clone());
            count_free_metavar_occurrences(b, bound, counts);
            if inserted {
                bound.remove(x);
            }
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                count_free_metavar_occurrences(a, bound, counts);
            }
        }
    }
}

fn subst_pat_keep_binders(
    pat: &CryptoExpr,
    map: &BTreeMap<String, CryptoExpr>,
    bound: &mut BTreeSet<String>,
) -> CryptoExpr {
    match pat {
        CryptoExpr::Var(x) => {
            if bound.contains(x) {
                CryptoExpr::Var(x.clone())
            } else {
                map.get(x).cloned().unwrap_or_else(|| CryptoExpr::Var(x.clone()))
            }
        }
        CryptoExpr::Const(c) => CryptoExpr::Const(c.clone()),
        CryptoExpr::UnOp(op, e) => {
            CryptoExpr::UnOp(*op, Box::new(subst_pat_keep_binders(e, map, bound)))
        }
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(subst_pat_keep_binders(l, map, bound)),
            Box::new(subst_pat_keep_binders(r, map, bound)),
        ),
        CryptoExpr::LetBind(x, r, b) => {
            let ri = subst_pat_keep_binders(r, map, bound);
            let ins = bound.insert(x.clone());
            let bi = subst_pat_keep_binders(b, map, bound);
            if ins {
                bound.remove(x);
            }
            CryptoExpr::LetBind(x.clone(), Box::new(ri), Box::new(bi))
        }
        CryptoExpr::Sample(x, d, b) => {
            let ins = bound.insert(x.clone());
            let bi = subst_pat_keep_binders(b, map, bound);
            if ins {
                bound.remove(x);
            }
            CryptoExpr::Sample(x.clone(), d.clone(), Box::new(bi))
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter()
                .map(|a| subst_pat_keep_binders(a, map, bound))
                .collect(),
        ),
    }
}

#[test]
fn w1_p2_09_all_153_rules_reject_sampled_non_linear_metavars() {
    let table = canonical_rule_table();
    assert_eq!(table.len(), 153);

    let impure = CryptoExpr::Sample("r".into(), "BitVec".into(), Box::new(v("r")));
    let mut checked_non_linear = 0usize;

    for rule in &table {
        let mut lhs_counts = BTreeMap::new();
        let mut rhs_counts = BTreeMap::new();
        count_free_metavar_occurrences(&rule.lhs, &mut BTreeSet::new(), &mut lhs_counts);
        count_free_metavar_occurrences(&rule.rhs, &mut BTreeSet::new(), &mut rhs_counts);

        let all_vars: BTreeSet<String> = lhs_counts
            .keys()
            .chain(rhs_counts.keys())
            .cloned()
            .collect();

        for mv in &all_vars {
            let lc = lhs_counts.get(mv).copied().unwrap_or(0);
            let rc = rhs_counts.get(mv).copied().unwrap_or(0);
            if lc != rc && lc.max(rc) >= 2 {
                // Build substitution with every OTHER metavar valid (and `mv` = Sample("r","BitVec",Var("r"))).
                let mut map = BTreeMap::new();
                for other in &all_vars {
                    map.insert(other.clone(), CryptoExpr::Var(format!("safe_{other}")));
                }
                if rule.rule_id == "rw_aead_aad_mismatch_reject" {
                    map.insert("ad1".into(), CryptoExpr::Const(CryptoConst::Sym("ad1".into())));
                    map.insert("ad2".into(), CryptoExpr::Const(CryptoConst::Sym("ad2".into())));
                }
                map.insert(mv.clone(), impure.clone());

                let (dir, pat) = if lc >= 2 {
                    (RewriteDir::Forward, &rule.lhs)
                } else {
                    (RewriteDir::Backward, &rule.rhs)
                };
                let target = subst_pat_keep_binders(pat, &map, &mut BTreeSet::new());
                assert_eq!(
                    apply_rule_root(rule, dir, &target),
                    None,
                    "W1-P2-09 violation: rule `{}` duplicated/contracted metavar `{}` ({} -> {}) MUST reject impure Sample!",
                    rule.rule_id,
                    mv,
                    lc,
                    rc
                );
                checked_non_linear += 1;
            }
        }
    }
    assert!(
        checked_non_linear >= 45,
        "expected >= 45 non-linear metavar checks across 153 rules, got {checked_non_linear}"
    );
}

// ============================================================================
// W1-P2-10: KeyPairGuard (`$kp$<id>`) in CryptoExpr
// ============================================================================

#[test]
fn w1_p2_10_keypair_guard_enforced_on_all_6_keypair_rules() {
    // 1. TDP rules
    for rule_id in ["rw_tdp_eval_invert", "rw_tdp_invert_eval"] {
        let rule = lookup_rule_ref(rule_id).unwrap();
        let make = |pk: &str, td: &str| {
            let mut m = BTreeMap::new();
            m.insert("pk".into(), v(pk));
            m.insert("td".into(), v(td));
            m.insert("x".into(), v("msg"));
            m.insert("y".into(), v("msg"));
            subst_pat_keep_binders(&rule.lhs, &m, &mut BTreeSet::new())
        };
        assert!(apply_rule_root(rule, RewriteDir::Forward, &make("pk$kp$42", "td$kp$42")).is_some());
        assert!(apply_rule_root(rule, RewriteDir::Forward, &make("pk$kp$1", "td$kp$2")).is_none());
        assert!(apply_rule_root(rule, RewriteDir::Forward, &make("pk", "td")).is_none());
        assert!(apply_rule_root(rule, RewriteDir::Forward, &make("pk$kp$", "td$kp$")).is_none());
    }

    // 2. KEM + rerand rules
    for rule_id in [
        "rw_kem_encaps_decaps_roundtrip",
        "rw_paillier_rerand_dec",
        "rw_elgamal_rerand_dec",
        "rw_gm_rerand_dec",
    ] {
        let rule = lookup_rule_ref(rule_id).unwrap();
        let make = |pk: &str, sk: &str| {
            let mut m = BTreeMap::new();
            m.insert("pk".into(), v(pk));
            m.insert("sk".into(), v(sk));
            m.insert("r".into(), v("rnd"));
            m.insert("c".into(), v("ct"));
            subst_pat_keep_binders(&rule.lhs, &m, &mut BTreeSet::new())
        };
        assert!(apply_rule_root(rule, RewriteDir::Forward, &make("pk$kp$7", "sk$kp$7")).is_some());
        assert!(apply_rule_root(rule, RewriteDir::Forward, &make("pk$kp$7", "sk$kp$8")).is_none());
        assert!(apply_rule_root(rule, RewriteDir::Forward, &make("pk", "sk")).is_none());
    }
}

// ============================================================================
// W1-P2-11, W1-P2-12, W1-P2-13, W1-P2-14: V1 & V2 Kernel Soundness
// ============================================================================

#[test]
fn w1_p2_11_unregistered_inline_call_callee_rejected_in_v2_cert() {
    let forged_callee = GameIr {
        name: "Oracle".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![GameStmt::Return {
            expr: CryptoExpr::Const(CryptoConst::Nat(99)),
        }],
    };
    let g0 = GameIr {
        name: "G0".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "Oracle".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    let g1 = GameIr {
        name: "G1".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "y".into(),
                expr: CryptoExpr::Const(CryptoConst::Nat(99)),
            },
            GameStmt::Return { expr: v("y") },
        ],
    };

    let mut games = BTreeMap::new();
    games.insert("G0".into(), g0.clone());
    games.insert("G1".into(), g1.clone());

    let mut cert = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        games,
        declared_assumptions: vec![],
        claimed_bound: RatBound::zero(),
        hops: vec![HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::InlineCall {
                    stmt_idx: 0,
                    callee: forged_callee.clone(),
                }],
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    let lim = CheckLimits::default();
    assert!(
        !check_certificate_v2(&cert, &lim).accepted,
        "unregistered InlineCall callee MUST be rejected"
    );

    // Once registered identically in cert.games, it MUST accept.
    cert.games.insert("Oracle".into(), forged_callee);
    cert.seal_pure_digest();
    assert!(check_certificate_v2(&cert, &lim).accepted);
}

#[test]
fn w1_p2_12_replay_prhl_steps_enforces_private_state_equality() {
    let lim = CheckLimits::default();
    let g_from = GameIr {
        name: "G0".into(),
        params: vec![],
        private_state: vec!["sk".into()],
        stmts: vec![GameStmt::Return {
            expr: CryptoExpr::Const(CryptoConst::Zero),
        }],
    };
    let g_to = GameIr {
        name: "G1".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![GameStmt::Return {
            expr: CryptoExpr::Const(CryptoConst::Zero),
        }],
    };
    assert!(
        replay_prhl_steps(&g_from, &g_to, &[], &lim).is_err(),
        "private_state mismatch MUST fail replay_prhl_steps"
    );
}

#[test]
fn w1_p2_13_cdh_removed_and_sub_unit_advantage_factor_rejected_in_v1_and_v2() {
    assert!(canonical_assumption_games("CDH").is_none());
    assert!(canonical_assumption_games("DLOG").is_none());

    let lim = CheckLimits::default();
    let half = NonNegRat::from_u64_ratio(1, 2).unwrap();
    let mut terms = BTreeMap::new();
    terms.insert("DDH".to_string(), half.clone());
    let half_bound = RatBound {
        const_part: NonNegRat::zero(),
        terms,
    };

    // V1 reduction with advantage_factor = 1/2 (< 1) MUST reject
    let mut v1 = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: vec!["DDH".into()],
        claimed_bound: half_bound.clone(),
        hops: vec![HopProof {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: half_bound.clone(),
            evidence: HopEvidence::Reduction(ReductionEvidence {
                assumption_name: "DDH".into(),
                adversary_name: "B".into(),
                advantage_factor: half.clone(),
                reduction_loss_term: half_bound.clone(),
                real_endpoint_trace: Some(proofoven_certcheck::ReductionEndpointTrace {
                    lhs: CryptoExpr::Const(CryptoConst::Zero),
                    rhs: CryptoExpr::Const(CryptoConst::Zero),
                    steps: vec![],
                }),
                ideal_endpoint_trace: Some(proofoven_certcheck::ReductionEndpointTrace {
                    lhs: CryptoExpr::Const(CryptoConst::Zero),
                    rhs: CryptoExpr::Const(CryptoConst::Zero),
                    steps: vec![],
                }),
            }),
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    v1.seal_pure_digest();
    assert!(
        !check_certificate(&v1, &lim).accepted,
        "V1 advantage_factor < 1 MUST be rejected"
    );

    // V2 reduction with advantage_factor = 1/2 (< 1) MUST reject
    let (ddh_real, ddh_ideal) = canonical_assumption_games("DDH").unwrap();
    let red_ctx = GameIr {
        name: "R".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "t".into(),
                oracle_name: "Chal".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("t") },
        ],
    };
    let g_real = proofoven_certcheck::inline_all_oracle_calls(&red_ctx, "Chal", &ddh_real).unwrap();
    let g_ideal =
        proofoven_certcheck::inline_all_oracle_calls(&red_ctx, "Chal", &ddh_ideal).unwrap();
    let mut games = BTreeMap::new();
    games.insert("G0".into(), GameIr { name: "G0".into(), ..g_real });
    games.insert("G1".into(), GameIr { name: "G1".into(), ..g_ideal });

    let mut v2 = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        games,
        declared_assumptions: vec!["DDH".into()],
        claimed_bound: half_bound.clone(),
        hops: vec![HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: half_bound.clone(),
            evidence: HopEvidenceV2::ReductionV2 {
                assumption_name: "DDH".into(),
                reduction_ctx: red_ctx,
                oracle_name: "Chal".into(),
                real_steps: vec![],
                ideal_steps: vec![],
                advantage_factor: half,
                reduction_loss_term: half_bound,
                custom_assumption_games: None,
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    v2.seal_pure_digest();
    assert!(
        !check_certificate_v2(&v2, &lim).accepted,
        "V2 advantage_factor < 1 MUST be rejected"
    );
}

#[test]
fn w1_p2_14_bijective_sample_rejects_private_state_with_oracle_call() {
    let lim = CheckLimits::default();
    let g = GameIr {
        name: "GBij".into(),
        params: vec![],
        private_state: vec!["k".into()],
        stmts: vec![
            GameStmt::Sample {
                var: "k".into(),
                domain: Domain::Bits { n: 8 },
            },
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "Enc".into(),
                args: vec![v("k")],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    let step = PrhlStep::BijectiveSample {
        stmt_idx: 0,
        var: "k".into(),
        param_var: "x".into(),
        fwd_expr: v("x"),
        inv_expr: v("x"),
        fwd_inv_steps: vec![],
        inv_fwd_steps: vec![],
    };
    assert!(
        apply_prhl_step(&g, &step, &lim).is_err(),
        "BijectiveSample on private_state variable with subsequent OracleCall MUST be rejected"
    );
}

// ============================================================================
// G-W1 Track A Regression Tests (G6, G9, G10, G13)
// ============================================================================

#[test]
fn g6_v1_reduction_enforces_symbolic_dominance_over_advantage_factor() {
    use proofoven_certcheck::{
        check_certificate, HopEvidence, HopProof, ProofCertificateV1, ReductionEndpointTrace,
        ReductionEvidence,
    };

    let lim = CheckLimits::default();
    let id_trace = || ReductionEndpointTrace {
        lhs: CryptoExpr::Const(CryptoConst::Zero),
        rhs: CryptoExpr::Const(CryptoConst::Zero),
        steps: vec![],
    };
    let make_cert = |loss: RatBound, factor: NonNegRat, red_loss: RatBound| {
        let mut cert = ProofCertificateV1 {
            schema_version: 1,
            rigor_level: RigorLevel::L3,
            protocol_name: "P".into(),
            theorem_name: "T".into(),
            typed_ir_blake3: VALID_BLAKE3.into(),
            proof_pure_digest: String::new(),
            claim_start: "G0".into(),
            claim_end: "G1".into(),
            declared_assumptions: vec!["DDH".into()],
            claimed_bound: loss.clone(),
            hops: vec![HopProof {
                from_game: "G0".into(),
                to_game: "G1".into(),
                loss,
                evidence: HopEvidence::Reduction(ReductionEvidence {
                    assumption_name: "DDH".into(),
                    adversary_name: "B".into(),
                    advantage_factor: factor,
                    reduction_loss_term: red_loss,
                    real_endpoint_trace: Some(id_trace()),
                    ideal_endpoint_trace: Some(id_trace()),
                }),
            }],
            axioms: vec!["propext".into()],
            lrat_proofs: vec![],
        };
        cert.seal_pure_digest();
        cert
    };

    let one = NonNegRat::one();
    let two = NonNegRat::from_u64(2);

    // 1. Zero reduction_loss_term MUST be rejected (Opus RT-2-1a)
    let cert_zero = make_cert(RatBound::zero(), one.clone(), RatBound::zero());
    assert!(
        !check_certificate(&cert_zero, &lim).accepted,
        "G6: V1 reduction with reduction_loss_term = 0 MUST be rejected"
    );

    // 2. Constant-only reduction_loss_term (missing Adv(DDH)) MUST be rejected
    let const_only = RatBound::of_rat(one.clone());
    let cert_const = make_cert(const_only.clone(), one.clone(), const_only);
    assert!(
        !check_certificate(&cert_const, &lim).accepted,
        "G6: V1 reduction with no symbolic term for DDH MUST be rejected"
    );

    // 3. Wrong assumption symbolic term (`Adv_PRF` instead of `Adv_DDH`) MUST be rejected
    let mut wrong_terms = BTreeMap::new();
    wrong_terms.insert("Adv_PRF".to_string(), one.clone());
    let wrong_bound = RatBound {
        const_part: NonNegRat::zero(),
        terms: wrong_terms,
    };
    let cert_wrong = make_cert(wrong_bound.clone(), one.clone(), wrong_bound);
    assert!(
        !check_certificate(&cert_wrong, &lim).accepted,
        "G6: V1 reduction with mismatched symbolic assumption term MUST be rejected"
    );

    // 4. Symbolic coefficient < advantage_factor (1 * Adv_DDH with advantage_factor = 2) MUST be rejected
    let mut one_ddh_terms = BTreeMap::new();
    one_ddh_terms.insert("Adv_DDH".to_string(), one.clone());
    let one_ddh = RatBound {
        const_part: NonNegRat::zero(),
        terms: one_ddh_terms,
    };
    let cert_under = make_cert(one_ddh.clone(), two.clone(), one_ddh.clone());
    assert!(
        !check_certificate(&cert_under, &lim).accepted,
        "G6: V1 reduction with coeff 1 < advantage_factor 2 MUST be rejected"
    );

    // 5. Honest `Adv(DDH)` with coeff >= advantage_factor MUST be accepted
    let mut two_ddh_terms = BTreeMap::new();
    two_ddh_terms.insert("Adv(DDH)".to_string(), two.clone());
    let two_ddh = RatBound {
        const_part: NonNegRat::zero(),
        terms: two_ddh_terms,
    };
    let cert_ok = make_cert(two_ddh.clone(), two, two_ddh);
    let unbound_res = check_certificate(&cert_ok, &lim);
    assert!(
        !unbound_res.accepted,
        "G6: default CheckLimits must reject standalone unbound V1 Reduction"
    );
    assert_eq!(
        unbound_res.diagnostic_code.as_deref(),
        Some("E_CERT_SOURCE_MISMATCH")
    );
    let binding = VerifiedSourceBinding::attest_verified_source(&cert_ok.typed_ir_blake3).unwrap();
    assert!(
        check_certificate_with_source_binding(&cert_ok, &lim, &binding).accepted,
        "G6: honest source-bound V1 reduction with 2 * Adv(DDH) and factor 2 should pass"
    );
    let wrong_digest = blake3::hash(b"wrong-source-digest.oven").to_hex().to_string();
    let wrong_binding = VerifiedSourceBinding::attest_verified_source(wrong_digest).unwrap();
    assert!(
        !check_certificate_with_source_binding(&cert_ok, &lim, &wrong_binding).accepted,
        "G6: mismatched VerifiedSourceBinding digest must reject V1 reduction"
    );
}

#[test]
fn g9_callee_closure_and_inline_call_footprint_parity() {
    let lim = CheckLimits::default();

    // RT-2-2: Callee `O_Read` reading free variable `x` not in `params ∪ private_state` MUST be rejected!
    let o_read = GameIr {
        name: "O_Read".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![GameStmt::Return { expr: v("x") }],
    };
    let g_caller_rt22 = GameIr {
        name: "G_RT22".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "x".into(),
                expr: CryptoExpr::Const(CryptoConst::One),
            },
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O_Read".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(
        apply_prhl_step(
            &g_caller_rt22,
            &PrhlStep::InlineCall {
                stmt_idx: 1,
                callee: o_read.clone(),
            },
            &lim
        )
        .is_err(),
        "G9 RT-2-2: InlineCall with open callee reading free caller var `x` MUST be rejected"
    );
    assert!(
        proofoven_certcheck::inline_all_oracle_calls(&g_caller_rt22, "O_Read", &o_read).is_err(),
        "G9 RT-2-2: inline_all_oracle_calls with open callee MUST be rejected"
    );

    // RT-2-3: Callee reusing dead caller local `tmp` MUST be rejected (1-to-1 parity with Lean)!
    let o_dead_tmp = GameIr {
        name: "O_Tmp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "tmp".into(),
                expr: CryptoExpr::Const(CryptoConst::One),
            },
            GameStmt::Return { expr: v("tmp") },
        ],
    };
    let g_caller_rt23 = GameIr {
        name: "G_RT23".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "tmp".into(),
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
            GameStmt::OracleCall {
                dst: "out".into(),
                oracle_name: "O_Tmp".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("out") },
        ],
    };
    assert!(
        apply_prhl_step(
            &g_caller_rt23,
            &PrhlStep::InlineCall {
                stmt_idx: 1,
                callee: o_dead_tmp,
            },
            &lim
        )
        .is_err(),
        "G9 RT-2-3: InlineCall with callee footprint colliding with dead caller var `tmp` MUST be rejected"
    );
}

#[test]
fn g10_metavariable_closedness_disjoint_frames_and_itree_purity() {
    use proofoven_certcheck::{lookup_rule_ref, CryptoBinOp, CryptoUnOp, RewriteDir};

    // 1. Erasing rules MUST NOT apply backward to synthesize unbound metavariables!
    let rw_itree = lookup_rule_ref("rw_itree_reject_uniform").unwrap();
    let uniform_app = CryptoExpr::App("uniform_accepted".into(), vec![v("rs0")]);
    assert_eq!(
        apply_rule_root(rw_itree, RewriteDir::Backward, &uniform_app),
        None,
        "G10: rw_itree_reject_uniform backward MUST be rejected (unbound `k`)"
    );

    let rw_sub_self = lookup_rule_ref("rw_sub_self").unwrap();
    assert_eq!(
        apply_rule_root(
            rw_sub_self,
            RewriteDir::Backward,
            &CryptoExpr::Const(CryptoConst::Zero)
        ),
        None,
        "G10: rw_sub_self backward MUST be rejected (unbound `a`)"
    );

    let rw_mul_zero = lookup_rule_ref("rw_mod_mul_zero").unwrap();
    assert_eq!(
        apply_rule_root(
            rw_mul_zero,
            RewriteDir::Backward,
            &CryptoExpr::Const(CryptoConst::Zero)
        ),
        None,
        "G10: rw_mod_mul_zero backward MUST be rejected (unbound `a`)"
    );

    let rw_dead_assign = lookup_rule_ref("rw_game_dead_assign_elim").unwrap();
    assert_eq!(
        apply_rule_root(rw_dead_assign, RewriteDir::Backward, &v("b0")),
        None,
        "G10: rw_game_dead_assign_elim backward MUST be rejected (unbound `r`)"
    );

    // 2. Disjoint FrameSep constructors prevent `fresh_frame(1) === fresh_frame(0)` collapse!
    let rw_comm = lookup_rule_ref("rw_frame_fresh_comm").unwrap();
    let rw_drop = lookup_rule_ref("rw_frame_indep_drop_unused").unwrap();

    // Legacy `frame_state` is rejected by rw_frame_fresh_comm
    let fs_pair = CryptoExpr::BinOp(
        CryptoBinOp::FrameSep,
        Box::new(CryptoExpr::App("frame_state".into(), vec![CryptoExpr::Const(CryptoConst::One)])),
        Box::new(CryptoExpr::App("frame_state".into(), vec![CryptoExpr::Const(CryptoConst::Zero)])),
    );
    assert_eq!(apply_rule_root(rw_comm, RewriteDir::Forward, &fs_pair), None);

    // `fresh_frame` commutes with `fresh_frame`, but CANNOT be dropped by `rw_frame_indep_drop_unused`
    let ff_pair = CryptoExpr::BinOp(
        CryptoBinOp::FrameSep,
        Box::new(CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Const(CryptoConst::One)])),
        Box::new(CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Const(CryptoConst::Zero)])),
    );
    assert!(apply_rule_root(rw_comm, RewriteDir::Forward, &ff_pair).is_some());
    assert_eq!(
        apply_rule_root(
            rw_drop,
            RewriteDir::Forward,
            &CryptoExpr::UnOp(CryptoUnOp::ProjFst, Box::new(ff_pair))
        ),
        None,
        "G10: rw_frame_indep_drop_unused MUST reject fresh_frame in second slot"
    );

    // `unused_frame` can be dropped by `rw_frame_indep_drop_unused`, but CANNOT commute via `rw_frame_fresh_comm`
    let fu_pair = CryptoExpr::BinOp(
        CryptoBinOp::FrameSep,
        Box::new(CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Const(CryptoConst::One)])),
        Box::new(CryptoExpr::App("unused_frame".into(), vec![CryptoExpr::Const(CryptoConst::Zero)])),
    );
    assert_eq!(
        apply_rule_root(rw_comm, RewriteDir::Forward, &fu_pair),
        None,
        "G10: rw_frame_fresh_comm MUST reject unused_frame"
    );
    assert!(
        apply_rule_root(
            rw_drop,
            RewriteDir::Forward,
            &CryptoExpr::UnOp(CryptoUnOp::ProjFst, Box::new(fu_pair))
        )
        .is_some()
    );

    // 3. `rw_itree_reject_uniform` requires pure `rs` and `k`
    let sampled_k = CryptoExpr::Sample("s".into(), "BitVec".into(), Box::new(v("s")));
    let impure_reject = CryptoExpr::App("reject_cond_dist".into(), vec![v("rs0"), sampled_k]);
    assert_eq!(
        apply_rule_root(rw_itree, RewriteDir::Forward, &impure_reject),
        None,
        "G10: rw_itree_reject_uniform MUST reject sampled `k`"
    );
}

#[test]
fn g13_symmetric_reversed_crypto_expr_equiv_hop() {
    use proofoven_certcheck::{
        check_certificate, CryptoBinOp, CryptoExprStep, ExprPath, HopEvidence, HopProof,
        ProofCertificateV1, RewriteDir,
    };

    let lim = CheckLimits::default();
    // Prove `m === m ^ 0` by replaying `rw_xor_zero_right` forward from rhs (`m ^ 0`) to lhs (`m`)!
    let lhs = v("m");
    let rhs = CryptoExpr::BinOp(
        CryptoBinOp::Xor,
        Box::new(v("m")),
        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
    );
    let step = CryptoExprStep {
        rule_id: "rw_xor_zero_right".into(),
        dir: RewriteDir::Forward,
        path: ExprPath::Here,
    };

    let mut cert_rev = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: vec![],
        claimed_bound: RatBound::zero(),
        hops: vec![HopProof {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidence::CryptoExprEquiv {
                lhs: lhs.clone(),
                rhs: rhs.clone(),
                steps: vec![step.clone()],
                reversed: true,
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert_rev.seal_pure_digest();
    assert!(
        check_certificate(&cert_rev, &lim).accepted,
        "G13: reversed: true CryptoExprEquiv replaying rhs -> lhs MUST be accepted"
    );

    // Flipping `reversed` to `false` without re-sealing breaks pure digest; even re-sealed it fails replay!
    let mut cert_fwd = cert_rev.clone();
    if let HopEvidence::CryptoExprEquiv { reversed, .. } = &mut cert_fwd.hops[0].evidence {
        *reversed = false;
    }
    assert!(
        !check_certificate(&cert_fwd, &lim).accepted,
        "G13: flipping reversed without re-sealing MUST fail digest check"
    );
    cert_fwd.seal_pure_digest();
    assert!(
        !check_certificate(&cert_fwd, &lim).accepted,
        "G13: forward replay of rhs -> lhs step on (lhs, rhs) MUST fail"
    );

    // Backward-compatibility: JSON without `"reversed"` field defaults to `false`
    let json = serde_json::to_string(&cert_fwd).unwrap();
    assert!(!json.contains("\"reversed\""), "reversed: false should be skipped in serialization");
    let parsed: ProofCertificateV1 = serde_json::from_str(&json).unwrap();
    assert_eq!(parsed, cert_fwd);
}

// ============================================================================
// G-W1 Round 2 Regression Tests (`RT2-2-1`, `RT2-2-2`, `RT2-2-3`)
// ============================================================================

#[test]
fn rt2_2_1_private_state_oracle_aliasing_rejected_across_prhl_steps() {
    use proofoven_certcheck::{CryptoBinOp, CryptoExprStep, ExprPath, RewriteDir};

    let lim = CheckLimits::default();

    // 1. Exact `RT2-2-1` exploit: BijectiveSample with `fwd_expr = u ^ s` where `s ∈ private_state`
    // and `rest` contains an `OracleCall` (`O_Copy(k)`) that can mutate `s`!
    let xor_ks = CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(v("k")), Box::new(v("s")));
    let xor_us = CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(v("u")), Box::new(v("s")));
    let g_zero_const = GameIr {
        name: "G_ZeroConst".into(),
        params: vec![],
        private_state: vec!["s".into()],
        stmts: vec![
            GameStmt::Assign {
                var: "s".into(),
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
            GameStmt::Sample {
                var: "k".into(),
                domain: Domain::Bits { n: 8 },
            },
            GameStmt::OracleCall {
                dst: "d".into(),
                oracle_name: "O_Copy".into(),
                args: vec![v("k")],
            },
            GameStmt::Return { expr: xor_ks },
        ],
    };
    let cancel_step = CryptoExprStep {
        rule_id: "rw_xor_cancel_right".into(),
        dir: RewriteDir::Forward,
        path: ExprPath::Here,
    };
    let bij_step = PrhlStep::BijectiveSample {
        stmt_idx: 1,
        var: "k".into(),
        param_var: "u".into(),
        fwd_expr: xor_us.clone(),
        inv_expr: xor_us,
        fwd_inv_steps: vec![cancel_step.clone()],
        inv_fwd_steps: vec![cancel_step.clone()],
    };
    assert!(
        apply_prhl_step(&g_zero_const, &bij_step, &lim).is_err(),
        "RT2-2-1: BijectiveSample MUST reject private_state parameter `s` when OracleCall occurs in tail"
    );

    // Opus R2-4: Even when `s` is OMITTED from `private_state`, an opaque `OracleCall` in tail
    // has `GameEnv -> GameEnv` semantics and can mutate `s`, so `BijectiveSample` MUST reject!
    let mut g_non_priv = g_zero_const.clone();
    g_non_priv.private_state.clear();
    assert!(
        apply_prhl_step(&g_non_priv, &bij_step, &lim).is_err(),
        "Opus R2-4: BijectiveSample MUST reject free parameter `s` when OracleCall occurs in tail even if `s` is omitted from private_state"
    );

    // Control: when there is NO `OracleCall` in tail, `BijectiveSample` with `u ^ s` succeeds;
    // AND when an `OracleCall` IS in tail, a constant-only bijection `u ^ 1` succeeds.
    let g_no_oracle = GameIr {
        name: "G_NoOracle".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "s".into(),
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
            GameStmt::Sample {
                var: "k".into(),
                domain: Domain::Bits { n: 8 },
            },
            GameStmt::Return {
                expr: CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(v("k")), Box::new(v("s"))),
            },
        ],
    };
    assert!(
        apply_prhl_step(&g_no_oracle, &bij_step, &lim).is_ok(),
        "control: BijectiveSample without OracleCall in tail should succeed"
    );
    let xor_u1 = CryptoExpr::BinOp(
        CryptoBinOp::Xor,
        Box::new(v("u")),
        Box::new(CryptoExpr::Const(CryptoConst::One)),
    );
    let const_bij_step = PrhlStep::BijectiveSample {
        stmt_idx: 1,
        var: "k".into(),
        param_var: "u".into(),
        fwd_expr: xor_u1.clone(),
        inv_expr: xor_u1,
        fwd_inv_steps: vec![cancel_step.clone()],
        inv_fwd_steps: vec![cancel_step.clone()],
    };
    assert!(
        apply_prhl_step(&g_non_priv, &const_bij_step, &lim).is_err(),
        "Kimi:RT-2-6: BijectiveSample `u ^ 1` with OracleCall in tail MUST be rejected under full-GameEnv semantics (OracleCall can overwrite `k`, TVD=1)"
    );

    // 2. AlphaRename of a `private_state` variable when an `OracleCall` is present MUST fail.
    assert!(
        apply_prhl_step(
            &g_zero_const,
            &PrhlStep::AlphaRename {
                old_var: "s".into(),
                new_var: "s_fresh".into(),
            },
            &lim
        )
        .is_err(),
        "RT2-2-1: AlphaRename MUST reject renaming private_state `s` when OracleCall is present"
    );

    // 3. LoopUnroll with `idx_var ∈ private_state` and an `OracleCall` inside body MUST fail.
    let g_loop_oracle = GameIr {
        name: "G_LoopOracle".into(),
        params: vec![],
        private_state: vec!["i".into()],
        stmts: vec![
            GameStmt::Loop {
                bound_expr: "2".into(),
                bound_val: 2,
                idx_var: "i".into(),
                body: vec![GameStmt::OracleCall {
                    dst: "d".into(),
                    oracle_name: "O_ReadIdx".into(),
                    args: vec![],
                }],
            },
            GameStmt::Return {
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
        ],
    };
    assert!(
        apply_prhl_step(&g_loop_oracle, &PrhlStep::LoopUnroll { stmt_idx: 0 }, &lim).is_err(),
        "RT2-2-1: LoopUnroll MUST reject private_state idx_var with OracleCall in loop body"
    );

    // 4. DeadAssignElim on `private_state` before OracleCall MUST fail (regression check).
    assert!(
        apply_prhl_step(&g_zero_const, &PrhlStep::DeadAssignElim { stmt_idx: 0 }, &lim).is_err(),
        "RT2-2-1: DeadAssignElim MUST reject eliminating write to private_state `s` before OracleCall"
    );

    // 5. SwapIndependent involving an OracleCall MUST fail (regression check).
    assert!(
        apply_prhl_step(&g_zero_const, &PrhlStep::SwapIndependent { stmt_idx: 1 }, &lim).is_err(),
        "RT2-2-1: SwapIndependent MUST reject swapping Sample with OracleCall"
    );
}

#[test]
fn rt2_2_2_duplicate_params_and_private_state_rejected_identically() {
    let lim = CheckLimits::default();

    // 1. Duplicate `private_state: ["s", "s"]` rejected in `validate_game_limits` & `InlineCall`
    let o_dup_priv = GameIr {
        name: "O_DupPriv".into(),
        params: vec![],
        private_state: vec!["s".into(), "s".into()],
        stmts: vec![GameStmt::Return { expr: v("s") }],
    };
    assert!(
        proofoven_certcheck::validate_game_limits(&o_dup_priv, &lim).is_err(),
        "RT2-2-2: validate_game_limits MUST reject duplicate private_state"
    );

    let g_caller = GameIr {
        name: "G_Caller".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O_DupPriv".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(
        apply_prhl_step(
            &g_caller,
            &PrhlStep::InlineCall {
                stmt_idx: 0,
                callee: o_dup_priv.clone(),
            },
            &lim
        )
        .is_err(),
        "RT2-2-2: InlineCall MUST reject callee with duplicate private_state"
    );
    assert!(
        proofoven_certcheck::inline_all_oracle_calls(&g_caller, "O_DupPriv", &o_dup_priv).is_err(),
        "RT2-2-2: inline_all_oracle_calls MUST reject callee with duplicate private_state"
    );

    // 2. Duplicate `params: ["x", "x"]` rejected in `validate_game_limits`
    let g_dup_param = GameIr {
        name: "G_DupParam".into(),
        params: vec!["x".into(), "x".into()],
        private_state: vec![],
        stmts: vec![GameStmt::Return { expr: v("x") }],
    };
    assert!(
        proofoven_certcheck::validate_game_limits(&g_dup_param, &lim).is_err(),
        "RT2-2-2: validate_game_limits MUST reject duplicate params"
    );

    // 3. Control: clean `private_state: ["s"]` succeeds identically with `["s"]` merge.
    let o_clean = GameIr {
        name: "O_Clean".into(),
        params: vec![],
        private_state: vec!["s".into()],
        stmts: vec![GameStmt::Return { expr: v("s") }],
    };
    let g_caller_clean = GameIr {
        name: "G_CallerClean".into(),
        params: vec![],
        private_state: vec!["c".into()],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O_Clean".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    let merged = apply_prhl_step(
        &g_caller_clean,
        &PrhlStep::InlineCall {
            stmt_idx: 0,
            callee: o_clean,
        },
        &lim,
    )
    .expect("clean InlineCall should succeed");
    assert_eq!(merged.private_state, vec!["c".to_string(), "s".to_string()]);
}

#[test]
fn rt2_2_3_forward_itree_reject_uniform_requires_indep_reject_param() {
    use proofoven_certcheck::{lookup_rule_ref, RewriteDir};

    let rw_itree = lookup_rule_ref("rw_itree_reject_uniform").unwrap();

    // 1. Exact `RT2-2-3` exploit: raw `Var("secret_key")` MUST be rejected forward!
    let secret_erasure = CryptoExpr::App(
        "reject_cond_dist".into(),
        vec![v("rs0"), v("secret_key")],
    );
    assert_eq!(
        apply_rule_root(rw_itree, RewriteDir::Forward, &secret_erasure),
        None,
        "RT2-2-3: forward rw_itree_reject_uniform MUST reject raw Var(\"secret_key\")"
    );

    // 2. Impure `indep_reject_param(Sample(...))` MUST be rejected!
    let sampled = CryptoExpr::Sample("s".into(), "BitVec".into(), Box::new(v("s")));
    let impure_wrapped = CryptoExpr::App(
        "reject_cond_dist".into(),
        vec![
            v("rs0"),
            CryptoExpr::App("indep_reject_param".into(), vec![sampled.clone()]),
        ],
    );
    assert_eq!(
        apply_rule_root(rw_itree, RewriteDir::Forward, &impure_wrapped),
        None,
        "RT2-2-3: forward rw_itree_reject_uniform MUST reject impure indep_reject_param"
    );

    // 3. Opus R2-5: `indep_reject_param(Var("bound"))` contains a free variable and MUST be rejected!
    let free_var_wrapped = CryptoExpr::App(
        "reject_cond_dist".into(),
        vec![
            v("rs0"),
            CryptoExpr::App("indep_reject_param".into(), vec![v("bound")]),
        ],
    );
    assert_eq!(
        apply_rule_root(rw_itree, RewriteDir::Forward, &free_var_wrapped),
        None,
        "Opus R2-5: forward rw_itree_reject_uniform MUST reject indep_reject_param with free var"
    );

    // 4. Valid closed pure `indep_reject_param(Nat(1))` with pure `rs0` MUST be accepted!
    let valid_reject = CryptoExpr::App(
        "reject_cond_dist".into(),
        vec![
            v("rs0"),
            CryptoExpr::App(
                "indep_reject_param".into(),
                vec![CryptoExpr::Const(CryptoConst::Nat(1))],
            ),
        ],
    );
    assert_eq!(
        apply_rule_root(rw_itree, RewriteDir::Forward, &valid_reject),
        Some(CryptoExpr::App("uniform_accepted".into(), vec![v("rs0")])),
        "Opus R2-5: forward rw_itree_reject_uniform MUST accept closed pure indep_reject_param"
    );

    // 4. Audit checks: `rw_aead_aad_mismatch_reject` rejects impure `m`, and
    // `rw_kem_implicit_reject_uniform` rejects impure `ct`.
    let rw_aead = lookup_rule_ref("rw_aead_aad_mismatch_reject").unwrap();
    let impure_aead = CryptoExpr::App(
        "aead_dec".into(),
        vec![
            v("k"),
            v("n"),
            CryptoExpr::Const(CryptoConst::Sym("ad2".into())),
            CryptoExpr::App(
                "aead_enc".into(),
                vec![
                    v("k"),
                    v("n"),
                    CryptoExpr::Const(CryptoConst::Sym("ad1".into())),
                    sampled.clone(),
                ],
            ),
        ],
    );
    assert_eq!(
        apply_rule_root(rw_aead, RewriteDir::Forward, &impure_aead),
        None,
        "RT2-2-3 audit: rw_aead_aad_mismatch_reject MUST reject impure m"
    );

    let rw_kem = lookup_rule_ref("rw_kem_implicit_reject_uniform").unwrap();
    let impure_kem = CryptoExpr::Sample(
        "s".into(),
        "BitVec".into(),
        Box::new(CryptoExpr::App("kem_reject".into(), vec![v("s"), sampled])),
    );
    assert_eq!(
        apply_rule_root(rw_kem, RewriteDir::Forward, &impure_kem),
        None,
        "RT2-2-3 audit: rw_kem_implicit_reject_uniform MUST reject impure ct"
    );
}

// ============================================================================
// G-W1 Round 3 & Opus Round 2 Regression Tests
// (`RT3-2-1`, `RT3-2-2`, `RT3-2-3`, `Opus R2-3`, `Opus R2-4`, `Opus R2-5`, `Opus R2-6`)
// ============================================================================

#[test]
fn rt3_2_1_canonical_keypair_provenance_and_rerand_purity() {
    use proofoven_certcheck::{validate_game_limits, CryptoUnOp};

    let lim = CheckLimits::default();

    // 1. Exact RT3-2-1 attack: arbitrary prefixes `pk_alice$kp$1` / `sk_mallory$kp$1` MUST reject!
    let rw_kem = lookup_rule_ref("rw_kem_encaps_decaps_roundtrip").unwrap();
    let forged_kem = CryptoExpr::App(
        "kem_decaps".into(),
        vec![
            v("sk_mallory$kp$1"),
            CryptoExpr::UnOp(
                CryptoUnOp::ProjFst,
                Box::new(CryptoExpr::App(
                    "kem_encaps".into(),
                    vec![v("pk_alice$kp$1"), CryptoExpr::Const(CryptoConst::One)],
                )),
            ),
        ],
    );
    assert_eq!(
        apply_rule_root(rw_kem, RewriteDir::Forward, &forged_kem),
        None,
        "RT3-2-1: non-canonical prefixes pk_alice$kp$1 / sk_mallory$kp$1 MUST reject"
    );

    // Canonical `pk$kp$1` / `sk$kp$1` succeeds at CryptoExpr rule level:
    let canon_kem = CryptoExpr::App(
        "kem_decaps".into(),
        vec![
            v("sk$kp$1"),
            CryptoExpr::UnOp(
                CryptoUnOp::ProjFst,
                Box::new(CryptoExpr::App(
                    "kem_encaps".into(),
                    vec![v("pk$kp$1"), CryptoExpr::Const(CryptoConst::One)],
                )),
            ),
        ],
    );
    assert!(apply_rule_root(rw_kem, RewriteDir::Forward, &canon_kem).is_some());

    // 2. Rerand rules MUST reject impure `r` and impure `c` (and non-canonical prefixes).
    let sampled = CryptoExpr::Sample("s".into(), "BitVec".into(), Box::new(v("s")));
    for (rule_id, rerand_fn) in [
        ("rw_paillier_rerand_dec", "paillier_rerand"),
        ("rw_elgamal_rerand_dec", "elgamal_rerand"),
        ("rw_gm_rerand_dec", "gm_rerand"),
    ] {
        let rule = lookup_rule_ref(rule_id).unwrap();
        let impure_r = CryptoExpr::BinOp(
            CryptoBinOp::Dec,
            Box::new(v("sk$kp$1")),
            Box::new(CryptoExpr::App(
                rerand_fn.into(),
                vec![v("pk$kp$1"), v("ct"), sampled.clone()],
            )),
        );
        assert_eq!(
            apply_rule_root(rule, RewriteDir::Forward, &impure_r),
            None,
            "RT3-2-1: {rule_id} MUST reject impure `r`"
        );
        let impure_c = CryptoExpr::BinOp(
            CryptoBinOp::Dec,
            Box::new(v("sk$kp$1")),
            Box::new(CryptoExpr::App(
                rerand_fn.into(),
                vec![v("pk$kp$1"), sampled.clone(), v("rnd")],
            )),
        );
        assert_eq!(
            apply_rule_root(rule, RewriteDir::Forward, &impure_c),
            None,
            "RT3-2-1: {rule_id} MUST reject impure `c`"
        );
        let non_canon = CryptoExpr::BinOp(
            CryptoBinOp::Dec,
            Box::new(v("sk_mallory$kp$1")),
            Box::new(CryptoExpr::App(
                rerand_fn.into(),
                vec![v("pk_alice$kp$1"), v("ct"), v("rnd")],
            )),
        );
        assert_eq!(
            apply_rule_root(rule, RewriteDir::Forward, &non_canon),
            None,
            "RT3-2-1: {rule_id} MUST reject non-canonical prefixes"
        );
    }

    // 3. GameIr validation MUST reject arbitrary Assign / Sample to `$kp$`-tagged identifiers.
    let g_forged_assign = GameIr {
        name: "G_ForgedKp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "sk_mallory$kp$1".into(),
                expr: CryptoExpr::Const(CryptoConst::Nat(99)),
            },
            GameStmt::Return {
                expr: v("sk_mallory$kp$1"),
            },
        ],
    };
    assert!(
        validate_game_limits(&g_forged_assign, &lim).is_err(),
        "RT3-2-1: arbitrary Assign to sk_mallory$kp$1 MUST reject"
    );

    let g_forged_canon = GameIr {
        name: "G_ForgedCanonKp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: CryptoExpr::Const(CryptoConst::Nat(10)),
            },
            GameStmt::Return { expr: v("pk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_forged_canon, &lim).is_err(),
        "RT3-2-1: non-keygen Assign to pk$kp$1 MUST reject"
    );

    let g_sample_kp = GameIr {
        name: "G_SampleKp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "sk$kp$1".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return { expr: v("sk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_sample_kp, &lim).is_err(),
        "RT3-2-1: Sample into sk$kp$1 MUST reject"
    );

    // Mismatched keygen calls for the same `$kp$1` id MUST reject:
    let g_mismatched_kg = GameIr {
        name: "G_MismatchedKg".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: CryptoExpr::UnOp(
                    CryptoUnOp::ProjFst,
                    Box::new(CryptoExpr::App(
                        "kem_keygen".into(),
                        vec![CryptoExpr::Const(CryptoConst::Nat(1))],
                    )),
                ),
            },
            GameStmt::Assign {
                var: "sk$kp$1".into(),
                expr: CryptoExpr::UnOp(
                    CryptoUnOp::ProjSnd,
                    Box::new(CryptoExpr::App(
                        "kem_keygen".into(),
                        vec![CryptoExpr::Const(CryptoConst::Nat(2))],
                    )),
                ),
            },
            GameStmt::Return { expr: v("pk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_mismatched_kg, &lim).is_err(),
        "RT3-2-1: conflicting keygen calls for $kp$1 MUST reject"
    );

    // Valid canonical keygen projections MUST accept:
    let g_valid_kg = GameIr {
        name: "G_ValidKg".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "seed".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: CryptoExpr::UnOp(
                    CryptoUnOp::ProjFst,
                    Box::new(CryptoExpr::App("kem_keygen".into(), vec![v("seed")])),
                ),
            },
            GameStmt::Assign {
                var: "sk$kp$1".into(),
                expr: CryptoExpr::UnOp(
                    CryptoUnOp::ProjSnd,
                    Box::new(CryptoExpr::App("kem_keygen".into(), vec![v("seed")])),
                ),
            },
            GameStmt::Return { expr: v("pk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_valid_kg, &lim).is_ok(),
        "RT3-2-1: canonical kem_keygen projections for pk$kp$1 / sk$kp$1 MUST accept"
    );
}

#[test]
fn rt3_2_2_loop_bound_expr_consistency_and_closedness() {
    use proofoven_certcheck::game_ir::callee_is_closed;
    use proofoven_certcheck::{stmt_reads, validate_game_limits};

    let lim = CheckLimits::default();

    // 1. Exact RT3-2-2 exploit: `bound_expr: "0", bound_val: 1` MUST reject at GameIr validation AND LoopUnroll!
    let g_desync = GameIr {
        name: "G_ZeroIterLoop".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "acc".into(),
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
            GameStmt::Loop {
                bound_expr: "0".into(),
                bound_val: 1,
                idx_var: "i".into(),
                body: vec![GameStmt::Assign {
                    var: "acc".into(),
                    expr: CryptoExpr::Const(CryptoConst::One),
                }],
            },
            GameStmt::Return { expr: v("acc") },
        ],
    };
    assert!(
        validate_game_limits(&g_desync, &lim).is_err(),
        "RT3-2-2: bound_expr \"0\" vs bound_val 1 MUST reject in validate_game_limits"
    );
    assert!(
        apply_prhl_step(&g_desync, &PrhlStep::LoopUnroll { stmt_idx: 1 }, &lim).is_err(),
        "RT3-2-2: LoopUnroll MUST reject bound_expr \"0\" vs bound_val 1"
    );

    // 2. Symbolic `bound_expr: "n", bound_val: 1` MUST reject in LoopUnroll!
    let g_sym_loop = GameIr {
        name: "G_SymLoop".into(),
        params: vec!["n".into()],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "acc".into(),
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
            GameStmt::Loop {
                bound_expr: "n".into(),
                bound_val: 1,
                idx_var: "i".into(),
                body: vec![GameStmt::Assign {
                    var: "acc".into(),
                    expr: CryptoExpr::Const(CryptoConst::One),
                }],
            },
            GameStmt::Return { expr: v("acc") },
        ],
    };
    assert!(validate_game_limits(&g_sym_loop, &lim).is_ok());
    assert!(
        apply_prhl_step(&g_sym_loop, &PrhlStep::LoopUnroll { stmt_idx: 1 }, &lim).is_err(),
        "RT3-2-2: LoopUnroll MUST reject symbolic bound_expr \"n\""
    );

    // 3. Free variable `n` in `bound_expr` MUST be tracked in `stmt_reads` and fail `callee_is_closed`!
    let open_loop_callee = GameIr {
        name: "O_OpenLoop".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Loop {
                bound_expr: "n".into(),
                bound_val: 0,
                idx_var: "i".into(),
                body: vec![],
            },
            GameStmt::Return {
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
        ],
    };
    assert!(stmt_reads(&open_loop_callee.stmts[0]).contains("n"));
    assert!(
        !callee_is_closed(&open_loop_callee),
        "RT3-2-2: callee looping over unbound free variable `n` MUST NOT be closed"
    );

    // 4. Blank `bound_expr` MUST reject!
    let g_blank = GameIr {
        name: "G_BlankLoop".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Loop {
                bound_expr: "   ".into(),
                bound_val: 1,
                idx_var: "i".into(),
                body: vec![],
            },
            GameStmt::Return {
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
        ],
    };
    assert!(validate_game_limits(&g_blank, &lim).is_err());
}

#[test]
fn opus_r2_3_infer_var_bits_stops_at_intervening_oracle_call() {
    use proofoven_certcheck::{CryptoExprStep, ExprPath, RewriteDir};

    let lim = CheckLimits::default();
    let cancel_step = CryptoExprStep {
        rule_id: "rw_xor_cancel_right".into(),
        dir: RewriteDir::Forward,
        path: ExprPath::Here,
    };
    let xor_pu = CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(v("p")), Box::new(v("u")));

    // `u` is sampled as Bits(1), then an opaque `OracleCall` intervenes (which could mutate `u := 2`!),
    // then `k <-$ Bits(1)` is sampled. `BijectiveSample` MUST NOT infer `u : Bits(1)` across the OracleCall!
    let g_intervening = GameIr {
        name: "G_R2_3".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "u".into(),
                domain: Domain::Bits { n: 1 },
            },
            GameStmt::OracleCall {
                dst: "d".into(),
                oracle_name: "O_MutateU".into(),
                args: vec![],
            },
            GameStmt::Sample {
                var: "k".into(),
                domain: Domain::Bits { n: 1 },
            },
            GameStmt::Return {
                expr: CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(v("k")), Box::new(v("u"))),
            },
        ],
    };
    let bij = PrhlStep::BijectiveSample {
        stmt_idx: 2,
        var: "k".into(),
        param_var: "p".into(),
        fwd_expr: xor_pu.clone(),
        inv_expr: xor_pu,
        fwd_inv_steps: vec![cancel_step.clone()],
        inv_fwd_steps: vec![cancel_step.clone()],
    };
    assert!(
        apply_prhl_step(&g_intervening, &bij, &lim).is_err(),
        "Opus R2-3: infer_var_bits MUST stop at intervening OracleCall"
    );

    // Control: when `u <-$ Bits(1)` is sampled AFTER the OracleCall, BijectiveSample succeeds!
    let g_after_oracle = GameIr {
        name: "G_R2_3_Control".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "d".into(),
                oracle_name: "O_MutateU".into(),
                args: vec![],
            },
            GameStmt::Sample {
                var: "u".into(),
                domain: Domain::Bits { n: 1 },
            },
            GameStmt::Sample {
                var: "k".into(),
                domain: Domain::Bits { n: 1 },
            },
            GameStmt::Return {
                expr: CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(v("k")), Box::new(v("u"))),
            },
        ],
    };
    assert!(
        apply_prhl_step(&g_after_oracle, &bij, &lim).is_ok(),
        "Opus R2-3 control: BijectiveSample with u sampled AFTER OracleCall should succeed"
    );
}

#[test]
fn opus_r2_6_max_rat_bits_4096_rejected_in_v2_cert() {
    use num_bigint::BigUint;
    use num_traits::One;

    let big_den = BigUint::one() << 4200usize;
    let huge_rat = NonNegRat::new(BigUint::one(), big_den).unwrap();
    let huge_bound = RatBound::of_rat(huge_rat);

    let g0 = GameIr {
        name: "G0".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![GameStmt::Return {
            expr: CryptoExpr::Const(CryptoConst::Zero),
        }],
    };
    let mut games = BTreeMap::new();
    games.insert("G0".into(), g0);
    let mut cert = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G0".into(),
        games,
        declared_assumptions: vec![],
        claimed_bound: huge_bound,
        hops: vec![],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    assert!(
        !check_certificate_v2(&cert, &CheckLimits::default()).accepted,
        "Opus R2-6: 1 / 2^4200 (> 4096 bits) MUST reject in check_certificate_v2"
    );
}

// ============================================================================
// G-W5 Phase 2 Batch 1 (`FAM-02`) Regression Tests
// (`EXT-GW5-79`, `EXT-GW5-80`, `EXT-GW5-101`, `EXT-GW5-116`, `EXT-GW5-220`,
//  `RT-2-2`, `RT-2-3`, `RT-2-6`, `RT-2-7`, `RT-5-14`)
// ============================================================================

#[test]
fn gw5_ext_79_is_indep_reject_param_whitelists_only_public_consts() {
    let rw_itree = lookup_rule_ref("rw_itree_reject_uniform").unwrap();
    for bad in [
        CryptoExpr::App("secret_key".into(), vec![]),
        CryptoExpr::Const(CryptoConst::Sym("secret_key".into())),
        CryptoExpr::Const(CryptoConst::Id),
        CryptoExpr::Const(CryptoConst::Bot),
        CryptoExpr::Const(CryptoConst::AllOnes),
        v("bound"),
    ] {
        let expr = CryptoExpr::App(
            "reject_cond_dist".into(),
            vec![v("rs0"), CryptoExpr::App("indep_reject_param".into(), vec![bad.clone()])],
        );
        assert_eq!(
            apply_rule_root(rw_itree, RewriteDir::Forward, &expr),
            None,
            "EXT-GW5-79: indep_reject_param({bad:?}) MUST be rejected"
        );
    }
    for ok in [
        CryptoExpr::Const(CryptoConst::Zero),
        CryptoExpr::Const(CryptoConst::One),
        CryptoExpr::Const(CryptoConst::Nat(1)),
        CryptoExpr::Const(CryptoConst::Nat(42)),
    ] {
        let expr = CryptoExpr::App(
            "reject_cond_dist".into(),
            vec![v("rs0"), CryptoExpr::App("indep_reject_param".into(), vec![ok.clone()])],
        );
        assert_eq!(
            apply_rule_root(rw_itree, RewriteDir::Forward, &expr),
            Some(CryptoExpr::App("uniform_accepted".into(), vec![v("rs0")])),
            "EXT-GW5-79 control: indep_reject_param({ok:?}) should succeed"
        );
    }
}

#[test]
fn gw5_ext_80_and_101_kp_provenance_tracks_bindings_and_mutations() {
    use proofoven_certcheck::{validate_game_limits, CryptoUnOp};

    let lim = CheckLimits::default();
    let pk_proj = |arg: CryptoExpr| {
        CryptoExpr::UnOp(
            CryptoUnOp::ProjFst,
            Box::new(CryptoExpr::App("pke_keygen".into(), vec![arg])),
        )
    };
    let sk_proj = |arg: CryptoExpr| {
        CryptoExpr::UnOp(
            CryptoUnOp::ProjSnd,
            Box::new(CryptoExpr::App("pke_keygen".into(), vec![arg])),
        )
    };

    // EXT-GW5-80: unbound free `sk$kp$1` read in Return MUST reject
    let g_free_sk = GameIr {
        name: "G_FreeSk".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "seed".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: pk_proj(v("seed")),
            },
            GameStmt::Return {
                expr: CryptoExpr::App("kem_decaps".into(), vec![v("sk$kp$1"), v("pk$kp$1")]),
            },
        ],
    };
    assert!(
        validate_game_limits(&g_free_sk, &lim).is_err(),
        "EXT-GW5-80: unbound free sk$kp$1 MUST reject"
    );

    // EXT-GW5-80: `$kp$` tag in private_state MUST reject
    let g_kp_priv = GameIr {
        name: "G_KpPriv".into(),
        params: vec![],
        private_state: vec!["sk$kp$1".into()],
        stmts: vec![GameStmt::Return {
            expr: CryptoExpr::Const(CryptoConst::Zero),
        }],
    };
    assert!(
        validate_game_limits(&g_kp_priv, &lim).is_err(),
        "EXT-GW5-80: $kp$ tag in private_state MUST reject"
    );

    // EXT-GW5-101: mutating `seed` between `pk$kp$1` and `sk$kp$1` assignments MUST reject
    let g_mutated_seed = GameIr {
        name: "G_MutatedSeed".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "seed".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: pk_proj(v("seed")),
            },
            GameStmt::Assign {
                var: "seed".into(),
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
            GameStmt::Assign {
                var: "sk$kp$1".into(),
                expr: sk_proj(v("seed")),
            },
            GameStmt::Return { expr: v("sk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_mutated_seed, &lim).is_err(),
        "EXT-GW5-101: mutating keygen arg `seed` between pk$kp$1 and sk$kp$1 MUST reject"
    );

    // Reassigning an already-bound `$kp$` variable MUST reject
    let g_reassign_kp = GameIr {
        name: "G_ReassignKp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "seed".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: pk_proj(v("seed")),
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: pk_proj(v("seed")),
            },
            GameStmt::Return { expr: v("pk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_reassign_kp, &lim).is_err(),
        "EXT-GW5-101: reassigning already-bound pk$kp$1 MUST reject"
    );

    // Assigning `$kp$` inside loop when keygen free var equals idx_var MUST reject
    let g_loop_idx_kp = GameIr {
        name: "G_LoopIdxKp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Loop {
                bound_expr: "2".into(),
                bound_val: 2,
                idx_var: "i".into(),
                body: vec![GameStmt::Assign {
                    var: "pk$kp$1".into(),
                    expr: pk_proj(v("i")),
                }],
            },
            GameStmt::Return {
                expr: CryptoExpr::Const(CryptoConst::Zero),
            },
        ],
    };
    assert!(
        validate_game_limits(&g_loop_idx_kp, &lim).is_err(),
        "EXT-GW5-101: $kp$ assignment inside loop depending on idx_var MUST reject"
    );

    // `ite` branch mutating `seed` after `pk$kp$1` MUST taint `kp$1`
    let g_ite_taint = GameIr {
        name: "G_IteTaint".into(),
        params: vec!["c".into()],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "seed".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: pk_proj(v("seed")),
            },
            GameStmt::If {
                cond: v("c"),
                then_stmts: vec![GameStmt::Assign {
                    var: "seed".into(),
                    expr: CryptoExpr::Const(CryptoConst::Zero),
                }],
                else_stmts: vec![],
            },
            GameStmt::Assign {
                var: "sk$kp$1".into(),
                expr: sk_proj(v("seed")),
            },
            GameStmt::Return { expr: v("sk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_ite_taint, &lim).is_err(),
        "EXT-GW5-101: ite branch mutating `seed` MUST taint kp$1"
    );

    // `ite` binding `sk$kp$1` only in `then` branch leaves `sk$kp$1` unbound after `ite`
    let g_ite_partial = GameIr {
        name: "G_ItePartial".into(),
        params: vec!["c".into()],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "seed".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: pk_proj(v("seed")),
            },
            GameStmt::If {
                cond: v("c"),
                then_stmts: vec![GameStmt::Assign {
                    var: "sk$kp$1".into(),
                    expr: sk_proj(v("seed")),
                }],
                else_stmts: vec![],
            },
            GameStmt::Return { expr: v("sk$kp$1") },
        ],
    };
    assert!(
        validate_game_limits(&g_ite_partial, &lim).is_err(),
        "EXT-GW5-80: sk$kp$1 bound only in then-branch MUST reject at Return"
    );

    // Control: clean pair bound with unmutated `seed` MUST still accept
    let g_clean = GameIr {
        name: "G_CleanKp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "seed".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "pk$kp$1".into(),
                expr: pk_proj(v("seed")),
            },
            GameStmt::Assign {
                var: "sk$kp$1".into(),
                expr: sk_proj(v("seed")),
            },
            GameStmt::Return {
                expr: CryptoExpr::App("kem_decaps".into(), vec![v("sk$kp$1"), v("pk$kp$1")]),
            },
        ],
    };
    assert!(
        validate_game_limits(&g_clean, &lim).is_ok(),
        "control: clean pk$kp$1 / sk$kp$1 pair should accept"
    );
}

#[test]
fn gw5_ext_116_rt_2_2_3_6_7_opaque_env_effect_guards() {
    use proofoven_certcheck::{CryptoExprStep, ExprPath};

    let lim = CheckLimits::default();

    // EXT-GW5-116: DeadAssignElim before AdvCall with empty read_state
    let g_adv_dae = GameIr {
        name: "G_AdvDae".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "x".into(),
                domain: Domain::Bits { n: 1 },
            },
            GameStmt::AdvCall {
                dst: "out".into(),
                adv_id: "A".into(),
                args: vec![],
                read_state: vec![],
                write_state: vec![],
            },
            GameStmt::Return { expr: v("out") },
        ],
    };
    assert!(
        apply_prhl_step(&g_adv_dae, &PrhlStep::DeadAssignElim { stmt_idx: 0 }, &lim).is_err(),
        "EXT-GW5-116: DeadAssignElim before AdvCall (read_state: []) MUST reject"
    );

    // RT-2-2: DeadAssignElim / AlphaRename / LoopUnroll with non-private_state + OracleCall
    let g_oracle_local = GameIr {
        name: "G_OracleLocal".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "x".into(),
                expr: CryptoExpr::Const(CryptoConst::Nat(42)),
            },
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(
        apply_prhl_step(&g_oracle_local, &PrhlStep::DeadAssignElim { stmt_idx: 0 }, &lim).is_err(),
        "RT-2-2: DeadAssignElim before OracleCall MUST reject even outside private_state"
    );
    assert!(
        apply_prhl_step(
            &g_oracle_local,
            &PrhlStep::AlphaRename {
                old_var: "x".into(),
                new_var: "z".into(),
            },
            &lim
        )
        .is_err(),
        "RT-2-2: AlphaRename with OracleCall MUST reject even outside private_state"
    );
    let g_oracle_loop = GameIr {
        name: "G_OracleLoop".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Loop {
                bound_expr: "2".into(),
                bound_val: 2,
                idx_var: "i".into(),
                body: vec![GameStmt::OracleCall {
                    dst: "y".into(),
                    oracle_name: "O".into(),
                    args: vec![],
                }],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(
        apply_prhl_step(&g_oracle_loop, &PrhlStep::LoopUnroll { stmt_idx: 0 }, &lim).is_err(),
        "RT-2-2: LoopUnroll with OracleCall in body MUST reject even outside private_state"
    );

    // RT-2-3: DeadAssignElim / AlphaRename / LoopUnroll with private_state + AdvCall read_state: []
    let g_adv_priv = GameIr {
        name: "G_AdvPriv".into(),
        params: vec![],
        private_state: vec!["x".into()],
        stmts: vec![
            GameStmt::Assign {
                var: "x".into(),
                expr: CryptoExpr::Const(CryptoConst::Nat(42)),
            },
            GameStmt::AdvCall {
                dst: "y".into(),
                adv_id: "A".into(),
                args: vec![],
                read_state: vec![],
                write_state: vec![],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(
        apply_prhl_step(&g_adv_priv, &PrhlStep::DeadAssignElim { stmt_idx: 0 }, &lim).is_err(),
        "RT-2-3: DeadAssignElim on private_state before AdvCall MUST reject"
    );
    assert!(
        apply_prhl_step(
            &g_adv_priv,
            &PrhlStep::AlphaRename {
                old_var: "x".into(),
                new_var: "z".into(),
            },
            &lim
        )
        .is_err(),
        "RT-2-3: AlphaRename on private_state with AdvCall MUST reject"
    );
    let g_adv_loop = GameIr {
        name: "G_AdvLoop".into(),
        params: vec![],
        private_state: vec!["i".into()],
        stmts: vec![
            GameStmt::Loop {
                bound_expr: "2".into(),
                bound_val: 2,
                idx_var: "i".into(),
                body: vec![GameStmt::AdvCall {
                    dst: "y".into(),
                    adv_id: "A".into(),
                    args: vec![],
                    read_state: vec![],
                    write_state: vec![],
                }],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(
        apply_prhl_step(&g_adv_loop, &PrhlStep::LoopUnroll { stmt_idx: 0 }, &lim).is_err(),
        "RT-2-3: LoopUnroll on private_state with AdvCall in body MUST reject"
    );

    // RT-2-6: BijectiveSample with non-private_state `k` and OracleCall in tail
    let g_bij_nonpriv = GameIr {
        name: "G_BijNonPriv".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "k".into(),
                domain: Domain::Bits { n: 8 },
            },
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("k") },
        ],
    };
    let xor_p1 = CryptoExpr::BinOp(
        CryptoBinOp::Xor,
        Box::new(v("p")),
        Box::new(CryptoExpr::Const(CryptoConst::One)),
    );
    let cancel = CryptoExprStep {
        rule_id: "rw_xor_cancel_right".into(),
        dir: RewriteDir::Forward,
        path: ExprPath::Here,
    };
    assert!(
        apply_prhl_step(
            &g_bij_nonpriv,
            &PrhlStep::BijectiveSample {
                stmt_idx: 0,
                var: "k".into(),
                param_var: "p".into(),
                fwd_expr: xor_p1.clone(),
                inv_expr: xor_p1,
                fwd_inv_steps: vec![cancel.clone()],
                inv_fwd_steps: vec![cancel],
            },
            &lim
        )
        .is_err(),
        "RT-2-6: BijectiveSample before OracleCall MUST reject even outside private_state"
    );

    // RT-2-7: InlineCall leaking local `tmp` or formal `arg` before later OracleCall
    let o_tmp = GameIr {
        name: "O".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Assign {
                var: "tmp".into(),
                expr: CryptoExpr::Const(CryptoConst::Nat(5)),
            },
            GameStmt::Return { expr: v("tmp") },
        ],
    };
    let g_inline_tmp = GameIr {
        name: "G_InlineTmp".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O".into(),
                args: vec![],
            },
            GameStmt::OracleCall {
                dst: "z".into(),
                oracle_name: "O2".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("z") },
        ],
    };
    assert!(
        apply_prhl_step(
            &g_inline_tmp,
            &PrhlStep::InlineCall {
                stmt_idx: 0,
                callee: o_tmp,
            },
            &lim
        )
        .is_err(),
        "RT-2-7: InlineCall leaking local `tmp` before later OracleCall MUST reject"
    );
    let o_param = GameIr {
        name: "O".into(),
        params: vec!["arg".into()],
        private_state: vec![],
        stmts: vec![GameStmt::Return { expr: v("arg") }],
    };
    let g_inline_param = GameIr {
        name: "G_InlineParam".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O".into(),
                args: vec![CryptoExpr::Const(CryptoConst::Nat(5))],
            },
            GameStmt::OracleCall {
                dst: "z".into(),
                oracle_name: "O2".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("z") },
        ],
    };
    assert!(
        apply_prhl_step(
            &g_inline_param,
            &PrhlStep::InlineCall {
                stmt_idx: 0,
                callee: o_param.clone(),
            },
            &lim
        )
        .is_err(),
        "RT-2-7: InlineCall leaking formal `arg` before later OracleCall MUST reject"
    );

    // Control: InlineCall with NO later OracleCall/AdvCall still succeeds
    let g_inline_clean = GameIr {
        name: "G_InlineClean".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "y".into(),
                oracle_name: "O".into(),
                args: vec![CryptoExpr::Const(CryptoConst::Nat(5))],
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(
        apply_prhl_step(
            &g_inline_clean,
            &PrhlStep::InlineCall {
                stmt_idx: 0,
                callee: o_param,
            },
            &lim
        )
        .is_ok(),
        "RT-2-7 control: InlineCall with no later OracleCall/AdvCall should succeed"
    );
}

#[test]
fn gw5_ext_220_rw_mba_neg_to_not_inc_rejects_untyped_neg() {
    use proofoven_certcheck::CryptoUnOp;

    let rule = lookup_rule_ref("rw_mba_neg_to_not_inc").unwrap();
    let untyped_neg = CryptoExpr::UnOp(
        CryptoUnOp::Neg,
        Box::new(CryptoExpr::Const(CryptoConst::Nat(2))),
    );
    assert_eq!(
        apply_rule_root(rule, RewriteDir::Forward, &untyped_neg),
        None,
        "EXT-GW5-220: rw_mba_neg_to_not_inc MUST reject untyped CryptoUnOp::Neg"
    );
    let untyped_neg_var = CryptoExpr::UnOp(CryptoUnOp::Neg, Box::new(v("x")));
    assert_eq!(
        apply_rule_root(rule, RewriteDir::Forward, &untyped_neg_var),
        None,
        "EXT-GW5-220: rw_mba_neg_to_not_inc MUST reject Neg(x)"
    );
    let not_to_neg = lookup_rule_ref("rw_mba_not_to_neg_dec").unwrap();
    let bad_sub = CryptoExpr::BinOp(
        CryptoBinOp::BvSub,
        Box::new(CryptoExpr::UnOp(CryptoUnOp::Neg, Box::new(v("x")))),
        Box::new(CryptoExpr::Const(CryptoConst::One)),
    );
    assert_eq!(
        apply_rule_root(not_to_neg, RewriteDir::Backward, &bad_sub),
        None,
        "EXT-GW5-220: rw_mba_not_to_neg_dec backward MUST reject untyped Neg"
    );
    let bv_neg_var = CryptoExpr::UnOp(CryptoUnOp::BvNeg, Box::new(v("x")));
    assert_eq!(
        apply_rule_root(rule, RewriteDir::Forward, &bv_neg_var),
        Some(CryptoExpr::BinOp(
            CryptoBinOp::BvAdd,
            Box::new(CryptoExpr::UnOp(CryptoUnOp::BvNot, Box::new(v("x")))),
            Box::new(CryptoExpr::Const(CryptoConst::One)),
        )),
        "EXT-GW5-220: rw_mba_neg_to_not_inc MUST accept CryptoUnOp::BvNeg"
    );
    assert_eq!(
        apply_rule_root(
            not_to_neg,
            RewriteDir::Forward,
            &CryptoExpr::UnOp(CryptoUnOp::BvNot, Box::new(v("x")))
        ),
        Some(CryptoExpr::BinOp(
            CryptoBinOp::BvSub,
            Box::new(CryptoExpr::UnOp(CryptoUnOp::BvNeg, Box::new(v("x")))),
            Box::new(CryptoExpr::Const(CryptoConst::One)),
        )),
        "EXT-GW5-220: rw_mba_not_to_neg_dec MUST produce CryptoUnOp::BvNeg"
    );
}

#[test]
fn gw5_rt_5_14_bijective_sample_nat_const_bits_domain() {
    use proofoven_certcheck::{CryptoExprStep, ExprPath};

    let lim = CheckLimits::default();
    let cancel = CryptoExprStep {
        rule_id: "rw_xor_cancel_right".into(),
        dir: RewriteDir::Forward,
        path: ExprPath::Here,
    };
    for (n, c, expect_ok) in [
        (8, 1, true),
        (1, 1, true),
        (1, 2, false),
        (128, 1, true),
    ] {
        let g = GameIr {
            name: "G_NatBits".into(),
            params: vec![],
            private_state: vec![],
            stmts: vec![
                GameStmt::Sample {
                    var: "k".into(),
                    domain: Domain::Bits { n },
                },
                GameStmt::Return { expr: v("k") },
            ],
        };
        let xor_pc = CryptoExpr::BinOp(
            CryptoBinOp::Xor,
            Box::new(v("p")),
            Box::new(CryptoExpr::Const(CryptoConst::Nat(c))),
        );
        let res = apply_prhl_step(
            &g,
            &PrhlStep::BijectiveSample {
                stmt_idx: 0,
                var: "k".into(),
                param_var: "p".into(),
                fwd_expr: xor_pc.clone(),
                inv_expr: xor_pc,
                fwd_inv_steps: vec![cancel.clone()],
                inv_fwd_steps: vec![cancel.clone()],
            },
            &lim,
        );
        assert_eq!(
            res.is_ok(),
            expect_ok,
            "RT-5-14: Bits({n}) xor Nat({c}) expected ok={expect_ok}, got {res:?}"
        );
    }
}

#[test]
fn b1_review_nested_loop_kp_provenance_preserves_outer_mutation() {
    use proofoven_certcheck::{validate_game_limits, CryptoUnOp};
    let g_nested = GameIr {
        name: "G_NestedKpLoop".into(),
        params: vec!["seed".into()],
        private_state: vec![],
        stmts: vec![
            GameStmt::Loop {
                bound_expr: "2".into(),
                bound_val: 2,
                idx_var: "i".into(),
                body: vec![
                    GameStmt::Assign {
                        var: "seed".into(),
                        expr: v("i"),
                    },
                    GameStmt::Loop {
                        bound_expr: "1".into(),
                        bound_val: 1,
                        idx_var: "j".into(),
                        body: vec![GameStmt::Assign {
                            var: "pk$kp$1".into(),
                            expr: CryptoExpr::UnOp(
                                CryptoUnOp::ProjFst,
                                Box::new(CryptoExpr::App("keygen".into(), vec![v("seed")])),
                            ),
                        }],
                    },
                ],
            },
            GameStmt::Return { expr: v("seed") },
        ],
    };
    assert!(
        validate_game_limits(&g_nested, &CheckLimits::default()).is_err(),
        "Batch 1 review #4: nested loop MUST inherit outer loop mutation of `seed` and reject `$kp$` assign"
    );
}

#[test]
fn d_fix_1_case_split_wrapped_v1_reduction_rejected_as_unbound() {
    use proofoven_certcheck::{
        check_certificate_json, has_v1_reduction_hop, ReductionEndpointTrace, RejectReason,
    };

    let lim = CheckLimits::default();
    let one = NonNegRat::one();
    let mut terms = BTreeMap::new();
    terms.insert("Adv(DDH)".to_string(), one);
    let loss = RatBound {
        const_part: NonNegRat::zero(),
        terms,
    };
    let id_trace = || ReductionEndpointTrace {
        lhs: v("x"),
        rhs: v("x"),
        steps: vec![],
    };
    let red_ev = HopEvidence::Reduction(ReductionEvidence {
        assumption_name: "DDH".into(),
        adversary_name: "B".into(),
        advantage_factor: NonNegRat::one(),
        reduction_loss_term: loss.clone(),
        real_endpoint_trace: Some(id_trace()),
        ideal_endpoint_trace: Some(id_trace()),
    });

    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T_case_split_red".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: vec!["DDH".into()],
        claimed_bound: loss.clone(),
        hops: vec![HopProof {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss,
            evidence: HopEvidence::CaseSplit {
                branches: vec![red_ev.clone()],
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();

    assert!(
        has_v1_reduction_hop(&cert),
        "has_v1_reduction_hop must detect Reduction wrapped inside CaseSplit"
    );

    let res = check_certificate(&cert, &lim);
    assert!(!res.accepted);
    assert!(
        matches!(res.reject_reason, Some(RejectReason::UnboundV1Reduction { .. })),
        "check_certificate must reject CaseSplit(Reduction) as UnboundV1Reduction, got {:?}",
        res.reject_reason
    );
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_SOURCE_MISMATCH")
    );

    let json = serde_json::to_string(&cert).unwrap();
    let res_json = check_certificate_json(&json);
    assert!(!res_json.accepted);
    assert!(
        matches!(
            res_json.reject_reason,
            Some(RejectReason::UnboundV1Reduction { .. })
        ),
        "check_certificate_json must reject CaseSplit(Reduction) as UnboundV1Reduction, got {:?}",
        res_json.reject_reason
    );
    assert_eq!(
        res_json.diagnostic_code.as_deref(),
        Some("E_CERT_SOURCE_MISMATCH")
    );

    let wrong_digest = blake3::hash(b"wrong-source-digest.oven").to_hex().to_string();
    let wrong_binding = VerifiedSourceBinding::attest_verified_source(wrong_digest).unwrap();
    let res_wrong = check_certificate_with_source_binding(&cert, &lim, &wrong_binding);
    assert!(!res_wrong.accepted);
    assert!(
        matches!(
            res_wrong.reject_reason,
            Some(RejectReason::UnboundV1Reduction { .. })
        ),
        "check_certificate_with_source_binding with wrong digest must reject CaseSplit(Reduction) as UnboundV1Reduction, got {:?}",
        res_wrong.reject_reason
    );

    let valid_binding =
        VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3).unwrap();
    let res_valid = check_certificate_with_source_binding(&cert, &lim, &valid_binding);
    assert!(
        res_valid.accepted,
        "matching VerifiedSourceBinding should accept structurally valid CaseSplit(Reduction): {:?}",
        res_valid.reject_reason
    );

    let mut cert_hybrid = cert.clone();
    cert_hybrid.hops[0].evidence = HopEvidence::HybridLift {
        count_expr: "q".into(),
        inner: Box::new(red_ev),
    };
    assert!(
        has_v1_reduction_hop(&cert_hybrid),
        "has_v1_reduction_hop must detect Reduction wrapped inside HybridLift"
    );

    let mut cert_no_red = cert;
    cert_no_red.hops[0].evidence = HopEvidence::CaseSplit {
        branches: vec![HopEvidence::CryptoExprEquiv {
            lhs: v("x"),
            rhs: v("x"),
            steps: vec![],
            reversed: false,
        }],
    };
    assert!(
        !has_v1_reduction_hop(&cert_no_red),
        "has_v1_reduction_hop must return false when CaseSplit contains no Reduction"
    );
}

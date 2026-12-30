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
    check_certificate, check_certificate_v2, lookup_rule_ref, replay_prhl_steps, CheckLimits,
    CryptoBinOp, CryptoConst, CryptoExpr, Domain, GameIr, GameStmt, HopEvidence, HopEvidenceV2,
    HopProof, HopProofV2, NonNegRat, PrhlStep, ProofCertificateV1, ProofCertificateV2, RatBound,
    ReductionEvidence, RewriteDir, RigorLevel,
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

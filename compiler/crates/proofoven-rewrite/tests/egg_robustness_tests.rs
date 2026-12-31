use proofoven_rewrite::{
    all_rules, alpha_equiv, alpha_normalize, check_domain_split, check_secret_escape, expr_to_sexp,
    is_registered_rule, parse_expr, prove_equiv, replay_trace, rule_manifest, verify_equiv_finite,
    CryptoAnalysis, CryptoData, CryptoLang, EggBudget, EquivOutcome, FiniteDomain,
    RewriteProofTrace, RewriteStep, RewriteStratum, Sort, Val,
};
use egg::{EGraph, Runner, Symbol};
use proofoven_syntax::{BinOp, CallArg, Expr, Span, Spanned};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

fn assert_proved(lhs: &str, rhs: &str) -> RewriteProofTrace {
    match prove_equiv(lhs, rhs, EggBudget::default()) {
        EquivOutcome::Proved(trace) => {
            assert!(trace.replayed_valid, "trace must be marked replayed_valid for {lhs} == {rhs}");
            replay_trace(&trace).expect("independent replay_trace must accept proved trace");
            trace
        }
        other => panic!("expected Proved({lhs} == {rhs}), got {other:?}"),
    }
}

fn assert_not_proved(lhs: &str, rhs: &str) {
    match prove_equiv(lhs, rhs, EggBudget::default()) {
        EquivOutcome::Proved(trace) => {
            panic!("FALSE POSITIVE! Unsound equivalence proved: {lhs} == {rhs} via {trace:?}")
        }
        EquivOutcome::NotEquivalent { .. } | EquivOutcome::SideConditionRejected { .. } => {}
        EquivOutcome::BudgetExhausted { reason, .. } => {
            panic!("unexpected budget exhaustion on rejection test ({lhs} vs {rhs}): {reason}")
        }
    }
}

// ── 1. Positive Proofs Across All 4 Strata ──────────────────────────────────

#[test]
fn positive_otp_and_modq_and_elgamal_blinding() {
    let t1 = assert_proved("(sample k $bits$128 (xor k m$t$b$128))", "(sample k $bits$128 k)");
    assert!(t1.used_rules.contains(&"rw_otp_mask_elim".to_string()));

    // Commuted OTP: `(sample k U (xor m k))` proved via `rw_xor_mask_left_elim` or `rw_xor_comm` + `rw_otp_mask_elim`
    let t2 = assert_proved("(sample k $bits$128 (xor m$t$b$128 k))", "(sample k $bits$128 k)");
    assert!(
        t2.used_rules.contains(&"rw_otp_mask_elim".to_string())
            || t2.used_rules.contains(&"rw_xor_mask_left_elim".to_string()),
        "expected rw_otp_mask_elim or rw_xor_mask_left_elim, got {:?}",
        t2.used_rules
    );

    // Vigenère / modular OTP / Shamir blinding
    let t3 = assert_proved("(sample k $zq$17 (add k m$t$z$17))", "(sample k $zq$17 k)");
    assert!(t3.used_rules.contains(&"rw_add_mask_elim".to_string()));

    // ElGamal / DDH re-randomization (requires matching group order: symbolic Z_q or explicit $grp$17)
    let t4 = assert_proved("(sample r $zq$17 (gexp g$grp$17 (add r x$t$z$17)))", "(sample r $zq$17 (gexp g$grp$17 r))");
    assert!(t4.used_rules.contains(&"rw_gexp_blind".to_string()));

    // Commuted ElGamal blinding `(add x r)` with symbolic group scalar Z_q
    let sym_x = proofoven_rewrite::lang::tag_var_name(
        "x",
        proofoven_rewrite::lang::parse_dist_token("$zq$q").unwrap(),
    );
    let t5 = assert_proved(
        &format!("(sample r $zq$q (gexp g (add {sym_x} r)))"),
        "(sample r $zq$q (gexp g r))",
    );
    assert!(t5.used_rules.contains(&"rw_gexp_blind".to_string()));
}

#[test]
fn positive_multistep_algebraic_and_group_chains() {
    assert_proved("(xor (xor a b) b)", "a");
    assert_proved("(xor (xor a 0) (xor b b))", "a");
    assert_proved("(xor (xor a b) (xor b c))", "(xor a c)");
    assert_proved("(add (add a 0) (sub c c))", "a");
    assert_proved("(mul (mul a 1) b)", "(mul b a)");

    assert_proved("(gmul (gexp g a) (gexp g b))", "(gexp g (add b a))");
    assert_proved("(gexp (gexp g a) b)", "(gexp g (mul a b))");
    assert_proved("(gmul (gexp g 0) (gexp g a))", "(gexp g a)");
    assert_proved("(gmul (gmul (gexp g a) (ginv (gexp g a))) (gexp g b))", "(gexp g b)");
}

#[test]
fn positive_ro_and_ssp_and_sampling_rules() {
    // Lazy <-> Eager <-> Presample ROM chain
    let t_ro = assert_proved("(eager_ro tag x)", "(presample tag x)");
    assert!(t_ro.used_rules.contains(&"rw_ro_lazy_eager".to_string()));
    assert!(t_ro.used_rules.contains(&"rw_ro_presample".to_string()));

    // Distinct domain tag split succeeds
    assert!(check_domain_split("enc", "mac").is_ok());
    let t_split = assert_proved("(indep_ro enc mac)", "(indep_ro mac enc)");
    assert!(t_split.used_rules.contains(&"rw_ro_domain_split".to_string()));

    // SSP package associativity, left/right identity, and parallel commutativity
    assert_proved("(comp (comp id_pkg p) (comp q r))", "(comp p (comp q r))");
    assert_proved("(comp (comp p id_pkg) q)", "(comp p q)");
    assert_proved("(par p q)", "(par q p)");

    // Dead sample elimination (U and Zq)
    let t_dead_u = assert_proved("(sample k $bits$128 m$t$b$128)", "m$t$b$128");
    assert!(t_dead_u.used_rules.contains(&"rw_dead_sample_elim".to_string()));
    let t_dead_zq = assert_proved("(sample k $zq$17 m$t$z$17)", "m$t$z$17");
    assert!(t_dead_zq.used_rules.contains(&"rw_dead_sample_elim_zq".to_string()));

    // Commuting independent samples (exact names and renamed binders)
    let t_comm = assert_proved(
        "(sample a U (sample b Zq (pair a b)))",
        "(sample b Zq (sample a U (pair a b)))",
    );
    assert!(t_comm.used_rules.contains(&"rw_sample_commute".to_string()));
    let t_comm_alpha = assert_proved(
        "(sample a U (sample b Zq (pair a b)))",
        "(sample y Zq (sample x U (pair x y)))",
    );
    assert!(t_comm_alpha.used_rules.contains(&"rw_sample_commute".to_string()));
}

// ── 2. Anti-False-Positive / Side-Condition Rejection Tests ─────────────────

#[test]
fn reject_two_time_pad() {
    assert_not_proved(
        "(sample k U (pair (xor k m1) (xor k m2)))",
        "(sample k1 U (sample k2 U (pair k1 k2)))",
    );
}

#[test]
fn reject_dependent_sample_commute() {
    assert_not_proved(
        "(sample r U (sample s (ro t r) (pair r s)))",
        "(sample s (ro t r) (sample r U (pair r s)))",
    );
    // Shadowed binder commute must also fail.
    assert_not_proved(
        "(sample k U (sample k Zq k))",
        "(sample k Zq (sample k U k))",
    );
}

#[test]
fn reject_non_bijective_and_mask() {
    assert_not_proved("(sample k U (and k m))", "(sample k U k)");
}

#[test]
fn reject_self_canceling_key() {
    assert_not_proved("(sample k $bits$128 (xor k k))", "(sample k $bits$128 k)");
    // Note: `(sample k $bits$128 (xor k k))` IS soundly equal to `0`.
    assert_proved("(sample k $bits$128 (xor k k))", "0");
}

#[test]
fn reject_domain_collision_split() {
    assert!(check_domain_split("t", "t").is_err());
    assert!(check_domain_split("", "mac").is_err());
    // Attempting a forged `rw_ro_domain_split` trace on colliding tags must fail replay.
    let forged = RewriteProofTrace {
        lhs: "(indep_ro t t)".to_string(),
        rhs: "(indep_ro t t)".to_string(),
        steps: vec![RewriteStep {
            rule_id: "rw_ro_domain_split".to_string(),
            direction: "forward".to_string(),
            before: "(indep_ro t t)".to_string(),
            after: "(indep_ro t t)".to_string(),
        }],
        used_rules: vec!["rw_ro_domain_split".to_string()],
        replayed_valid: false,
        reversed: false,
    };
    assert!(replay_trace(&forged).is_err());
}

#[test]
fn reject_secret_escape() {
    assert!(check_secret_escape("a", "(pair (gexp g a) a)").is_err());
    assert!(check_secret_escape("a", "(add a r)").is_err());
    assert!(check_secret_escape("a", "(ro h a)").is_err());
    assert!(check_secret_escape("a", "(gexp a x)").is_err());
    assert!(check_secret_escape("a", "(gexp g (pair a b))").is_err());

    // Valid hidden exponent contexts pass cleanly.
    assert!(check_secret_escape("a", "(pair (gexp g a) (gexp g b))").is_ok());
    assert!(check_secret_escape("a", "(gexp g (mul a r))").is_ok());
    // Shadowed binder is independent of outer secret.
    assert!(check_secret_escape("a", "(sample a U (pair a (gexp g a)))").is_ok());
}

// ── 3. Alpha-Equivalence & Order Independence ───────────────────────────────

#[test]
fn alpha_equivalence_and_binder_renaming() {
    let e1 = parse_expr("(sample k U (xor k m))").unwrap();
    let e2 = parse_expr("(sample x_99 U (xor x_99 m))").unwrap();
    assert_eq!(alpha_normalize(&e1).to_string(), alpha_normalize(&e2).to_string());
    assert!(alpha_equiv(&e1, &e2));

    // Free variable collision avoidance: free `__b0` must NOT be captured by canonical binder!
    let e_free = parse_expr("(sample k U (xor k __b0))").unwrap();
    let e_diff = parse_expr("(sample k U (xor k k))").unwrap();
    assert!(!alpha_equiv(&e_free, &e_diff));

    // Renamed proof yields identical Proved verdict
    let t_orig = assert_proved("(sample k $bits$128 (xor k m$t$b$128))", "(sample k $bits$128 k)");
    let t_ren = assert_proved("(sample x_99 $bits$128 (xor x_99 m$t$b$128))", "(sample z_42 $bits$128 z_42)");
    assert!(t_orig.replayed_valid && t_ren.replayed_valid);
    assert!(t_ren.used_rules.contains(&"rw_otp_mask_elim".to_string()));
}

// ── 4. Budget Exhaustion Safety ─────────────────────────────────────────────

#[test]
fn budget_exhaustion_on_deep_ac_chain_is_fast_and_safe() {
    let vars: Vec<String> = (0..16).map(|i| format!("v{i}")).collect();
    let mut lhs = vars[0].clone();
    let mut rhs = vars[15].clone();
    for i in 1..16 {
        lhs = format!("(xor {lhs} {})", vars[i]);
        rhs = format!("(add {rhs} {})", vars[15 - i]);
    }
    let tight = EggBudget {
        node_limit: 50,
        iter_limit: 3,
        time_limit_ms: 50,
        ..EggBudget::default()
    };
    let start = Instant::now();
    let outcome = prove_equiv(&lhs, &rhs, tight);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_millis() < 100,
        "tight budget took {} ms (must be < 100 ms)",
        elapsed.as_millis()
    );
    match outcome {
        EquivOutcome::BudgetExhausted { nodes, iterations, .. } => {
            assert!(nodes > 0 || iterations > 0);
        }
        other => panic!("expected BudgetExhausted on deep 16-var AC chain, got {other:?}"),
    }
}

// ── 5. Corrupted / Forged Trace Rejection ───────────────────────────────────

#[test]
fn corrupted_trace_rejected_by_independent_replayer() {
    let valid = assert_proved("(eager_ro tag x)", "(presample tag x)");
    assert!(valid.steps.len() >= 2);

    // 1) Mutate rule ID to an unregistered rule
    let mut bad_rule = valid.clone();
    bad_rule.steps[0].rule_id = "rw_fake_unsound".to_string();
    bad_rule.used_rules.push("rw_fake_unsound".to_string());
    assert!(replay_trace(&bad_rule).is_err());

    // 2) Mutate intermediate step `after` to break chain
    let mut broken_chain = valid.clone();
    broken_chain.steps[0].after = "(xor x y)".to_string();
    assert!(replay_trace(&broken_chain).is_err());

    // 3) Mutate step direction so rewrite no longer applies
    let mut bad_dir = valid.clone();
    bad_dir.steps[0].direction = "backward".to_string();
    assert!(replay_trace(&bad_dir).is_err());

    // 4) Forged empty trace claiming inequivalent terms
    let empty_forgery = RewriteProofTrace {
        lhs: "a".to_string(),
        rhs: "b".to_string(),
        steps: Vec::new(),
        used_rules: Vec::new(),
        replayed_valid: false,
        reversed: false,
    };
    assert!(replay_trace(&empty_forgery).is_err());

    // 5) Forged backward OTP mask introducing self-dependent `(xor k k)`
    let forged_back_otp = RewriteProofTrace {
        lhs: "(sample k U k)".to_string(),
        rhs: "(sample k U (xor k k))".to_string(),
        steps: vec![RewriteStep {
            rule_id: "rw_otp_mask_elim".to_string(),
            direction: "backward".to_string(),
            before: "(sample k U k)".to_string(),
            after: "(sample k U (xor k k))".to_string(),
        }],
        used_rules: vec!["rw_otp_mask_elim".to_string()],
        replayed_valid: false,
        reversed: false,
    };
    assert!(replay_trace(&forged_back_otp).is_err());

    // 6) Mutated valid OTP trace claiming `(sample k U m)`
    let valid_otp = assert_proved(
        "(sample k $bits$128 (xor k m$t$b$128))",
        "(sample k $bits$128 k)",
    );
    let mut bad_otp = valid_otp.clone();
    bad_otp.rhs = "(sample k $bits$128 m$t$b$128)".to_string();
    bad_otp.steps.last_mut().unwrap().after = "(sample k $bits$128 m$t$b$128)".to_string();
    assert!(replay_trace(&bad_otp).is_err());
}

// ── 6. Finite-Domain Exhaustive Semantic Distribution Verification ──────────

#[test]
fn finite_domain_exact_tvd_checks() {
    let mut env = BTreeMap::new();
    env.insert("m".to_string(), Val::Int(5));
    env.insert("m1".to_string(), Val::Int(1));
    env.insert("m2".to_string(), Val::Int(6));
    env.insert("x".to_string(), Val::Int(3));
    env.insert("a".to_string(), Val::Int(2));
    env.insert("b".to_string(), Val::Int(4));

    // Sound OTP on Bits(3): TVD == 0
    assert_eq!(
        verify_equiv_finite("(sample k U (xor k m))", "(sample k U k)", FiniteDomain::Bits(3), &env)
            .unwrap(),
        (0, 1)
    );
    // Sound mod-q OTP on Z_5: TVD == 0
    let mut env_z5 = BTreeMap::new();
    env_z5.insert("m".to_string(), Val::Int(3));
    env_z5.insert("x".to_string(), Val::Int(4));
    assert_eq!(
        verify_equiv_finite("(sample k Zq (add k m))", "(sample k Zq k)", FiniteDomain::Zq(5), &env_z5)
            .unwrap(),
        (0, 1)
    );
    // Sound mod-4 OTP on Z_4: TVD == 0
    assert_eq!(
        verify_equiv_finite("(sample k Zq (add k m))", "(sample k Zq k)", FiniteDomain::Zq(4), &env_z5)
            .unwrap(),
        (0, 1)
    );
    // Sound ElGamal blinding on Z_5: TVD == 0
    assert_eq!(
        verify_equiv_finite(
            "(sample r Zq (gexp g (add r x)))",
            "(sample r Zq (gexp g r))",
            FiniteDomain::Zq(5),
            &env_z5,
        )
        .unwrap(),
        (0, 1)
    );
    // Sound group exponent addition on Z_5: TVD == 0
    assert_eq!(
        verify_equiv_finite(
            "(gmul (gexp g a) (gexp g b))",
            "(gexp g (add a b))",
            FiniteDomain::Zq(5),
            &env,
        )
        .unwrap(),
        (0, 1)
    );
    // Sound lazy <-> eager <-> presample RO on Z_5: TVD == 0
    assert_eq!(
        verify_equiv_finite("(eager_ro tag x)", "(presample tag x)", FiniteDomain::Zq(5), &env_z5)
            .unwrap(),
        (0, 1)
    );

    // Unsound Two-Time Pad on Bits(3): TVD > 0!
    let ttp_tvd = verify_equiv_finite(
        "(sample k U (pair (xor k m1) (xor k m2)))",
        "(sample k1 U (sample k2 U (pair k1 k2)))",
        FiniteDomain::Bits(3),
        &env,
    )
    .unwrap();
    assert!(ttp_tvd.0 > 0, "Two-Time Pad MUST have TVD > 0, got {ttp_tvd:?}");

    // Unsound AND-mask on Bits(3): TVD > 0!
    let and_tvd = verify_equiv_finite(
        "(sample k U (and k m))",
        "(sample k U k)",
        FiniteDomain::Bits(3),
        &env,
    )
    .unwrap();
    assert!(and_tvd.0 > 0, "AND-mask MUST have TVD > 0, got {and_tvd:?}");

    // Unsound self-canceling key `(xor k k)` vs `k` on Bits(3): TVD > 0!
    let self_tvd = verify_equiv_finite(
        "(sample k U (xor k k))",
        "(sample k U k)",
        FiniteDomain::Bits(3),
        &env,
    )
    .unwrap();
    assert!(self_tvd.0 > 0, "self-xor key MUST have TVD > 0, got {self_tvd:?}");
}

// ── 7. AST-to-CryptoLang Translation & Manifest Integrity ───────────────────

#[test]
fn expr_to_sexp_translates_syntax_ast() {
    let sp = Span::default();
    let e = Expr::Binary {
        op: BinOp::Xor,
        lhs: Box::new(Spanned::new(Expr::Ident("k".to_string()), sp)),
        rhs: Box::new(Spanned::new(
            Expr::Call {
                callee: Box::new(Spanned::new(Expr::Ident("gexp".to_string()), sp)),
                using: Vec::new(),
                args: vec![
                    CallArg {
                        name: None,
                        value: Spanned::new(Expr::Ident("g".to_string()), sp),
                    },
                    CallArg {
                        name: None,
                        value: Spanned::new(Expr::Int(0), sp),
                    },
                ],
            },
            sp,
        )),
    };
    assert_eq!(expr_to_sexp(&e), "(xor k (gexp g 0))");
}

#[test]
fn rule_manifest_covers_all_4_strata_and_bijects_lean_1_to_1() {
    let manifest = rule_manifest();
    assert_eq!(manifest.len(), 153, "expected exact 153 rules across 4 strata, got {}", manifest.len());

    // All 4 strata represented
    let strata: BTreeSet<RewriteStratum> = manifest.iter().map(|r| r.stratum).collect();
    assert!(strata.contains(&RewriteStratum::Algebraic));
    assert!(strata.contains(&RewriteStratum::Distributional));
    assert!(strata.contains(&RewriteStratum::OracleRom));
    assert!(strata.contains(&RewriteStratum::PackageHop));

    // Unique rule IDs, valid BLAKE3 hashes, and `is_registered_rule` matches
    let mut ids = BTreeSet::new();
    for meta in &manifest {
        assert!(ids.insert(meta.id.clone()), "duplicate rule_id '{}'", meta.id);
        assert!(is_registered_rule(&meta.id));
        assert_eq!(meta.lean_theorem, format!("{}_sound", meta.id));
        assert_eq!(meta.blake3_hash.len(), 64, "expected 64-char BLAKE3 hex hash");
    }
    assert!(!is_registered_rule("rw_does_not_exist"));

    // Read Lean 4 `RewriteSoundness.lean` and assert exact 1-to-1 bijection + zero `sorry`
    let lean_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../lean/ProofOven/Metatheory/RewriteSoundness.lean");
    let lean_src = std::fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));

    // Check zero `sorry` / `admit` tokens in Lean code (ignoring comments).
    let mut in_block_comment = false;
    for (lineno, line) in lean_src.lines().enumerate() {
        let mut s = line;
        if in_block_comment {
            if let Some(end) = s.find("-/") {
                s = &s[end + 2..];
                in_block_comment = false;
            } else {
                continue;
            }
        }
        while let Some(start) = s.find("/-") {
            if let Some(end) = s[start + 2..].find("-/") {
                let after = &s[start + 2 + end + 2..];
                if s[..start].split("--").next().unwrap_or("").contains("sorry") {
                    panic!("RewriteSoundness.lean line {} contains `sorry`", lineno + 1);
                }
                s = after;
            } else {
                s = &s[..start];
                in_block_comment = true;
                break;
            }
        }
        let code = s.split("--").next().unwrap_or("");
        for tok in code.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            assert_ne!(
                tok,
                "sorry",
                "RewriteSoundness.lean line {} contains `sorry`!",
                lineno + 1
            );
            assert_ne!(
                tok,
                "admit",
                "RewriteSoundness.lean line {} contains `admit`!",
                lineno + 1
            );
        }
    }

    // Collect every `theorem rw_*_sound` declaration in Lean.
    let mut lean_rw_theorems = BTreeSet::new();
    for line in lean_src.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("theorem ") {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if name.starts_with("rw_") && name.ends_with("_sound") {
                lean_rw_theorems.insert(name);
            }
        }
    }

    let rust_expected: BTreeSet<String> = manifest.iter().map(|r| r.lean_theorem.clone()).collect();
    let missing_in_lean: Vec<_> = rust_expected.difference(&lean_rw_theorems).cloned().collect();
    let extra_in_lean: Vec<_> = lean_rw_theorems.difference(&rust_expected).cloned().collect();
    assert!(
        missing_in_lean.is_empty() && extra_in_lean.is_empty(),
        "Rust <-> Lean bijection mismatch!\nmissing in Lean: {missing_in_lean:?}\nextra in Lean: {extra_in_lean:?}"
    );
}

// ── 8. Join-Semilattice Analysis & Sorted E-Graph Soundness Tests ───────────

#[test]
fn crypto_analysis_merge_obeys_semilattice_commutativity_associativity_idempotence() {
    let mk = |sym: Option<&str>,
              fvs: &[&str],
              esc: bool,
              eff: bool,
              c: Option<i64>,
              conflict: bool,
              u: bool,
              sort: Sort|
     -> CryptoData {
        let mut free_vars = BTreeSet::new();
        let mut var_counts = BTreeMap::new();
        for &v in fvs {
            let s = Symbol::from(v);
            free_vars.insert(s);
            var_counts.insert(s, 1);
        }
        CryptoData {
            symbol: sym.map(Symbol::from),
            free_vars,
            var_counts,
            has_secret_escape: esc,
            has_effect: eff,
            domain_tags: BTreeSet::new(),
            constant: c,
            const_conflict: conflict,
            is_uniform: u,
            sort,
            domain: None,
        }
    };

    let samples = vec![
        mk(None, &[], false, false, None, false, false, Sort::Unknown),
        mk(Some("a"), &["a", "b"], true, false, Some(1), false, false, Sort::BitVec),
        mk(Some("b"), &["b", "c"], false, true, Some(2), false, true, Sort::Group),
        mk(Some("a"), &["a"], false, false, Some(1), false, false, Sort::ZMod),
        mk(None, &["b"], true, true, None, true, false, Sort::Pkg),
        mk(Some("z"), &["a", "b", "c"], false, false, Some(0), false, false, Sort::Dist),
        mk(None, &[], false, true, None, false, false, Sort::Conflict),
    ];

    // Idempotence: merge(a, a) == a
    for a in &samples {
        assert_eq!(CryptoAnalysis::merge_data(a, a), *a, "merge must be idempotent");
    }

    // Commutativity: merge(a, b) == merge(b, a)
    for a in &samples {
        for b in &samples {
            let ab = CryptoAnalysis::merge_data(a, b);
            let ba = CryptoAnalysis::merge_data(b, a);
            assert_eq!(ab, ba, "merge must be commutative for {a:?} vs {b:?}");
        }
    }

    // Associativity: merge(merge(a, b), c) == merge(a, merge(b, c))
    for a in &samples {
        for b in &samples {
            for c in &samples {
                let lhs = CryptoAnalysis::merge_data(&CryptoAnalysis::merge_data(a, b), c);
                let rhs = CryptoAnalysis::merge_data(a, &CryptoAnalysis::merge_data(b, c));
                assert_eq!(lhs, rhs, "merge must be associative for ({a:?}, {b:?}, {c:?})");
            }
        }
    }

    // Constant conflict specifically: Some(1) ⊔ Some(2) => (None, const_conflict = true)
    let c1 = mk(None, &[], false, false, Some(1), false, false, Sort::Unknown);
    let c2 = mk(None, &[], false, false, Some(2), false, false, Sort::Unknown);
    let c12 = CryptoAnalysis::merge_data(&c1, &c2);
    assert_eq!(c12.constant, None);
    assert!(c12.const_conflict);
    // Merging back with Some(1) stays conflicted (associativity preserved!)
    let c121 = CryptoAnalysis::merge_data(&c12, &c1);
    assert_eq!(c121.constant, None);
    assert!(c121.const_conflict);
}

#[test]
fn secret_escape_is_preserved_under_eclass_merge_in_both_orders() {
    // Unioning an escaping term `(xor secret_k m)` with an innocuous term `pub_x`
    // MUST preserve `has_secret_escape == true` regardless of union argument order!
    for reverse in [false, true] {
        let mut egraph: EGraph<CryptoLang, CryptoAnalysis> = EGraph::default();
        let esc_id = egraph.add_expr(&parse_expr("(xor secret_k m)").unwrap());
        let ok_id = egraph.add_expr(&parse_expr("pub_x").unwrap());
        assert!(egraph[esc_id].data.has_secret_escape);
        assert!(!egraph[ok_id].data.has_secret_escape);

        if reverse {
            egraph.union(ok_id, esc_id);
        } else {
            egraph.union(esc_id, ok_id);
        }
        egraph.rebuild();

        let root = egraph.find(esc_id);
        assert_eq!(root, egraph.find(ok_id));
        assert!(
            egraph[root].data.has_secret_escape,
            "merging escaping e-class with innocuous e-class (reverse={reverse}) MUST NOT erase has_secret_escape!"
        );
    }
}

#[test]
fn sort_inference_and_sort_conflict_block_cross_sort_rewrites() {
    // 1. Verify bottom-up sort inference across all 5 known sorts + Conflict.
    let mut eg: EGraph<CryptoLang, CryptoAnalysis> = EGraph::default();
    let bv = eg.add_expr(&parse_expr("(xor a b)").unwrap());
    let rot = eg.add_expr(&parse_expr("(rotl a 3)").unwrap());
    let cat = eg.add_expr(&parse_expr("(concat a b)").unwrap());
    let grp = eg.add_expr(&parse_expr("(gexp g x)").unwrap());
    let gmul = eg.add_expr(&parse_expr("(gmul g gid)").unwrap());
    let zmod = eg.add_expr(&parse_expr("(add x y)").unwrap());
    let dist = eg.add_expr(&parse_expr("(sample k U (xor k m))").unwrap());
    let pkg = eg.add_expr(&parse_expr("(comp id_pkg p)").unwrap());
    let ro = eg.add_expr(&parse_expr("(ro tag x)").unwrap());
    assert_eq!(eg[bv].data.sort, Sort::BitVec);
    assert_eq!(eg[rot].data.sort, Sort::BitVec);
    assert_eq!(eg[cat].data.sort, Sort::BitVec);
    assert_eq!(eg[grp].data.sort, Sort::Group);
    assert_eq!(eg[gmul].data.sort, Sort::Group);
    assert_eq!(eg[zmod].data.sort, Sort::ZMod);
    assert_eq!(eg[dist].data.sort, Sort::Dist);
    assert_eq!(eg[pkg].data.sort, Sort::Pkg);
    assert_eq!(eg[ro].data.sort, Sort::Pkg);

    // 2. Cross-sort rewrites MUST be blocked by SortGuard:
    // BitVec rule (`xor`) must NOT fire on Group or Pkg terms.
    assert_not_proved("(xor (gexp g a) (gexp g b))", "(xor (gexp g b) (gexp g a))");
    assert_not_proved("(xor (gexp g a) (gexp g a))", "0");
    assert_not_proved("(xor (comp id_pkg p) 0)", "(comp id_pkg p)");

    // Group rule (`gmul`/`gexp`) must NOT fire on BitVec or Pkg terms.
    assert_not_proved("(gmul (xor a b) (xor c d))", "(gmul (xor c d) (xor a b))");
    assert_not_proved("(gmul (xor a b) gid)", "(xor a b)");
    assert_not_proved("(gexp (xor a b) 0)", "gid");
    assert_not_proved("(gexp (gexp g (gexp g a)) b)", "(gexp g (mul (gexp g a) b))");

    // ZMod rule (`add`/`mul`/`sub`) must NOT fire on Group or BitVec terms.
    assert_not_proved("(add (gexp g a) (gexp g b))", "(add (gexp g b) (gexp g a))");
    assert_not_proved("(add (xor a b) 0)", "(xor a b)");
    assert_not_proved("(sub (gexp g a) (gexp g a))", "0");

    // 3. Merging BitVec and Group e-classes produces Sort::Conflict and blocks all algebraic rules on it.
    let mut conflict_eg: EGraph<CryptoLang, CryptoAnalysis> = EGraph::default();
    let e_bv = conflict_eg.add_expr(&parse_expr("(xor a 0)").unwrap());
    let e_grp = conflict_eg.add_expr(&parse_expr("(gmul g gid)").unwrap());
    let e_a = conflict_eg.add_expr(&parse_expr("a").unwrap());
    let e_g = conflict_eg.add_expr(&parse_expr("g").unwrap());
    conflict_eg.union(e_bv, e_grp);
    conflict_eg.rebuild();
    assert_eq!(conflict_eg[conflict_eg.find(e_bv)].data.sort, Sort::Conflict);

    let runner = Runner::default()
        .with_egraph(conflict_eg)
        .with_iter_limit(5)
        .run(&all_rules());
    // Neither `rw_xor_zero_right` (`-> a`) nor `rw_gmul_id_right` (`-> g`) may fire on the Conflict e-class!
    assert_ne!(
        runner.egraph.find(e_bv),
        runner.egraph.find(e_a),
        "BitVec rule must NOT fire on Conflict e-class"
    );
    assert_ne!(
        runner.egraph.find(e_grp),
        runner.egraph.find(e_g),
        "Group rule must NOT fire on Conflict e-class"
    );

    // 4. Forged cross-sort trace must also be rejected by independent `replay_trace`.
    let forged_cross_sort = RewriteProofTrace {
        lhs: "(xor (gexp g a) (gexp g a))".to_string(),
        rhs: "0".to_string(),
        steps: vec![RewriteStep {
            rule_id: "rw_xor_self".to_string(),
            direction: "forward".to_string(),
            before: "(xor (gexp g a) (gexp g a))".to_string(),
            after: "0".to_string(),
        }],
        used_rules: vec!["rw_xor_self".to_string()],
        replayed_valid: false,
        reversed: false,
    };
    assert!(
        replay_trace(&forged_cross_sort).is_err(),
        "forged cross-sort rw_xor_self on Group operands must fail replay_trace"
    );
}

// ── 9. Phase 4A: 65-Rule Batch Scaling & Memory-Ceiling Stress Tests ────────

#[test]
fn egg_65_rule_batch_scaling_and_memory_ceiling_stress() {
    let strict_budget = EggBudget {
        node_limit: 4_000,
        iter_limit: 30,
        time_limit_ms: 250,
        ..EggBudget::default()
    };

    // Representative batch covering all 4 new Phase 4A rule families:
    //  1) BitVec / ARX / masking
    //  2) Modular arithmetic, Group & Bilinear Pairing
    //  3) TDP, NTT, Homomorphic Encryption & General Unused Sampling
    //  4) Stateful RO repeat, AEAD, KEM & Sequential Package Composition
    let cases: &[(&str, &str)] = &[
        // Family 1: BitVec / ARX
        (
            "(xor (or (and (bnot (bnot (rotr (rotl bv_x 7) 7))) (bnot (bnot (rotr (rotl bv_x 7) 7)))) 0) (and bv_y 0))",
            "bv_x",
        ),
        ("(xor bv_y (xor bv_y (or bv_z bv_z)))", "bv_z"),
        ("(xor (xor (bnot (bnot bv_a)) bv_b) bv_b)", "bv_a"),
        // Family 2: Modular Arithmetic, Group & Pairing
        (
            "(sub (add (mul 1 (add 0 (neg (neg zm_a)))) zm_b) zm_b)",
            "zm_a",
        ),
        ("(add (mul zm_a 0) (sub zm_c zm_c))", "0"),
        (
            "(gmul (ginv (ginv (gexp g 1))) (gmul (ginv h) h))",
            "g",
        ),
        (
            "(pairing (gexp g1 zm_a) (gexp g2 zm_b))",
            "(gexp (pairing g1 g2) (mul zm_a zm_b))",
        ),
        // Family 3: TDP (paired keys), NTT (canonical poly), & General Non-Empty Unused Sample
        (
            "(tdp_eval pk$kp$1 (tdp_inv td$kp$1 (tdp_inv td$kp$1 (tdp_eval pk$kp$1 tdp_m))))",
            "tdp_m",
        ),
        ("(ntt (intt (intt (ntt poly1$ntt$1))))", "poly1$ntt$1"),
        ("(sample r_unused $dist$nonempty$custom (intt (ntt poly2$ntt$1)))", "poly2$ntt$1"),
        // Family 4: Stateful RO repeat, AEAD, KEM (paired keys) & PkgSeq
        (
            "(ro_repeat tag ro_in)",
            "(pair (presample tag ro_in) (eager_ro tag ro_in))",
        ),
        (
            "(aead_dec aead_k nonce ad (aead_enc aead_k nonce ad (xor (xor msg pad) pad)))",
            "msg",
        ),
        (
            "(kem_decaps sk$kp$1 (kem_encaps pk$kp$1 kem_r))",
            "(kem_ss pk$kp$1 kem_r)",
        ),
        (
            "(pkg_seq (pkg_seq pkg_p pkg_q) pkg_r)",
            "(pkg_seq pkg_p (pkg_seq pkg_q pkg_r))",
        ),
    ];

    let batch_start = Instant::now();
    for &(lhs, rhs) in cases {
        let outcome = prove_equiv(lhs, rhs, strict_budget);
        match outcome {
            EquivOutcome::Proved(trace) => {
                assert!(
                    trace.replayed_valid,
                    "trace must be replayed_valid for {lhs} == {rhs}"
                );
                replay_trace(&trace).unwrap_or_else(|e| {
                    panic!("independent replay_trace failed for {lhs} == {rhs}: {e}")
                });
            }
            other => panic!("expected Proved({lhs} == {rhs}) under strict budget, got {other:?}"),
        }
    }
    let elapsed_ms = batch_start.elapsed().as_millis();

    // Memory-ceiling stress check: saturate all 17 complex LHS+RHS terms together in one shared
    // e-graph with all 65 rules under strict node_limit=4_000 and time_limit=250ms.
    let shared_start = Instant::now();
    let mut shared_eg: EGraph<CryptoLang, CryptoAnalysis> = EGraph::default();
    let mut pairs = Vec::with_capacity(cases.len());
    for &(lhs, rhs) in cases {
        let l = shared_eg.add_expr(&parse_expr(lhs).unwrap());
        let r = shared_eg.add_expr(&parse_expr(rhs).unwrap());
        pairs.push((l, r, lhs, rhs));
    }
    shared_eg.rebuild();

    let runner = Runner::default()
        .with_egraph(shared_eg)
        .with_node_limit(4_000)
        .with_iter_limit(15)
        .with_time_limit(std::time::Duration::from_millis(250))
        .run(&all_rules());
    let shared_ms = shared_start.elapsed().as_millis();

    assert!(
        runner.egraph.total_size() <= 4_500,
        "shared 65-rule e-graph blew up: {} nodes",
        runner.egraph.total_size()
    );
    for (l, r, lhs, rhs) in pairs {
        assert_eq!(
            runner.egraph.find(l),
            runner.egraph.find(r),
            "shared 65-rule saturation missed equivalence: {lhs} == {rhs}"
        );
    }

    // In release mode, both batch and shared saturation must complete well under 250 ms.
    if !cfg!(debug_assertions) {
        assert!(
            elapsed_ms < 250,
            "65-rule batch scaling took {elapsed_ms} ms (must be < 250 ms in release)"
        );
        assert!(
            shared_ms < 250,
            "65-rule shared saturation took {shared_ms} ms (must be < 250 ms in release)"
        );
    }
    eprintln!(
        "[65-rule scaling] batch={}ms, shared={}ms, shared_nodes={}, shared_iters={}",
        elapsed_ms,
        shared_ms,
        runner.egraph.total_size(),
        runner.iterations.len()
    );
}

// ── 10. Phase 4B: 120-Rule Batch Scaling & Memory-Ceiling Stress Test ───────

#[test]
fn egg_120_rule_batch_scaling_and_memory_ceiling_stress() {
    let strict_budget = EggBudget {
        node_limit: 5_000,
        iter_limit: 30,
        time_limit_ms: 300,
        ..EggBudget::default()
    };

    // Representative multi-stratum batch exercising all 4 Phase 4B rule families:
    //  1) BitVec / Masking / Shift / DeMorgan / ARX
    //  2) Modular Ring / Field / Group / Pairing
    //  3) Commitments / NTT / LWE / Left-Masking / Rerand / Goldreich-Levin
    //  4) Stateful Package / Oracle / AEAD / KEM / FO / PRF-PRG / Hybrid
    let cases: &[(&str, &str)] = &[
        // Family 1: BitVec / Shift / DeMorgan / ARX
        (
            "(and (and (or bv_a (and bv_a bv_b)) (rotl (rotr (shl (shr bv_a 0) 0) 0) 0)) bv_m)",
            "(and bv_a bv_m)",
        ),
        ("(bnot (and bv_a bv_b))", "(or (bnot bv_b) (bnot bv_a))"),
        ("(bnot (or bv_a bv_b))", "(and (bnot bv_b) (bnot bv_a))"),
        ("(xor (bnot bv_a) (bnot bv_b))", "(xor bv_a bv_b)"),
        ("(and (and bv_x bv_m) bv_m)", "(and bv_x bv_m)"),
        ("(xor (bsub bv_x bv_x) (and bv_a (or bv_a bv_b)))", "bv_a"),
        // Family 2: Modular Ring / Group / Pairing
        (
            "(sub (add (mul 0 zm_z) (add (neg 0) (add (neg zm_k) zm_k))) 0)",
            "0",
        ),
        (
            "(mul zm_a (add zm_b zm_c))",
            "(add (mul zm_a zm_b) (mul zm_a zm_c))",
        ),
        (
            "(mul (add zm_a zm_b) zm_c)",
            "(add (mul zm_a zm_c) (mul zm_b zm_c))",
        ),
        (
            "(gmul (ginv gid) (gmul gid (gexp (gmul g h) zm_a)))",
            "(gmul (gexp g zm_a) (gexp h zm_a))",
        ),
        ("(gexp g (neg zm_a))", "(ginv (gexp g zm_a))"),
        (
            "(gmul (pairing (ginv g1) g2) (pairing g1 g2))",
            "gid",
        ),
        (
            "(gmul (pairing gid g2) (pairing g1 gid))",
            "gid",
        ),
        (
            "(pairing (gmul g1 g2) h)",
            "(gmul (pairing g1 h) (pairing g2 h))",
        ),
        // Family 3: Commitments / NTT / LWE / Left-Masking / Rerand / Goldreich-Levin
        (
            "(gmul (pedersen_commit zm_m1 zm_r1) (pedersen_commit zm_m2 zm_r2))",
            "(pedersen_commit (add zm_m1 zm_m2) (add zm_r1 zm_r2))",
        ),
        ("(gmul (pedersen_commit 0 0) g)", "g"),
        ("(ntt (add zm_p1 zm_p2))", "(add (ntt zm_p1) (ntt zm_p2))"),
        ("(add (lwe_sample lwe_a lwe_s lwe_e) 0)", "(lwe_sample lwe_a lwe_s lwe_e)"),
        (
            "(sample k $bits$128 (xor msg$t$b$128 k))",
            "(sample k $bits$128 k)",
        ),
        (
            "(sample k $zq$17 (add msg$t$z$17 k))",
            "(sample k $zq$17 k)",
        ),
        ("(sample k $zqstar$17 (mul 1 k))", "(sample k $zqstar$17 k)"),
        ("(paillier_dec sk$kp$2 (paillier_rerand pk$kp$2 c_p r_p))", "(paillier_dec sk$kp$2 c_p)"),
        ("(elgamal_dec sk$kp$3 (elgamal_rerand pk$kp$3 c_eg r_eg))", "(elgamal_dec sk$kp$3 c_eg)"),
        ("(gm_dec sk$kp$4 (gm_rerand pk$kp$4 c_gm r_gm))", "(gm_dec sk$kp$4 c_gm)"),
        ("(xor (gl_bit bv_x 0) bv_y)", "bv_y"),
        // Family 4: Stateful Package / Oracle / AEAD / FO / Hybrid
        ("(pkg_seq id_pkg (pkg_seq pkg_p id_pkg))", "pkg_p"),
        ("(aead_dec k_aead n_aead $str$ad_bad (aead_enc k_aead n_aead $str$ad_good pt))", "bot"),
        ("(fo_enc pk_fo m_fo (ro tag_fo m_fo))", "(fo_derand_enc pk_fo tag_fo m_fo)"),
        ("(hybrid pkg_h pkg_h)", "pkg_h"),
    ];

    let batch_start = Instant::now();
    for &(lhs, rhs) in cases {
        let outcome = prove_equiv(lhs, rhs, strict_budget);
        match outcome {
            EquivOutcome::Proved(trace) => {
                assert!(
                    trace.replayed_valid,
                    "trace must be replayed_valid for {lhs} == {rhs}"
                );
                replay_trace(&trace).unwrap_or_else(|e| {
                    panic!("independent replay_trace failed for {lhs} == {rhs}: {e}")
                });
            }
            other => panic!("expected Proved({lhs} == {rhs}) under strict 120-rule budget, got {other:?}"),
        }
    }
    let elapsed_ms = batch_start.elapsed().as_millis();

    // Verify AAD-mismatch guard rejects identical AAD tags (anti-false-positive check).
    assert_not_proved("(aead_dec k n ad1 (aead_enc k n ad1 pt))", "bot");
    // Verify domain-sep comm guard rejects colliding tags.
    assert_not_proved("(ro_dom_sep t1 t1 x)", "(ro_dom_sep t1 t2 x)");

    // Memory-ceiling stress check: saturate all 33 complex Phase 4B LHS+RHS terms together
    // in one shared e-graph with all 120 rules under strict node_limit=5_000 and time_limit=300ms.
    let shared_start = Instant::now();
    let mut shared_eg: EGraph<CryptoLang, CryptoAnalysis> = EGraph::default();
    let mut pairs = Vec::with_capacity(cases.len());
    for &(lhs, rhs) in cases {
        let l = shared_eg.add_expr(&parse_expr(lhs).unwrap());
        let r = shared_eg.add_expr(&parse_expr(rhs).unwrap());
        pairs.push((l, r, lhs, rhs));
    }
    shared_eg.rebuild();

    let runner = Runner::default()
        .with_egraph(shared_eg)
        .with_node_limit(5_000)
        .with_iter_limit(15)
        .with_time_limit(std::time::Duration::from_millis(300))
        .run(&all_rules());
    let shared_ms = shared_start.elapsed().as_millis();

    assert!(
        runner.egraph.total_size() <= 7_500,
        "shared 120-rule e-graph blew up: {} nodes",
        runner.egraph.total_size()
    );
    for (l, r, lhs, rhs) in pairs {
        assert_eq!(
            runner.egraph.find(l),
            runner.egraph.find(r),
            "shared 120-rule saturation missed equivalence: {lhs} == {rhs}"
        );
    }

    if !cfg!(debug_assertions) {
        assert!(
            elapsed_ms < 300,
            "120-rule batch scaling took {elapsed_ms} ms (must be < 300 ms in release)"
        );
        assert!(
            shared_ms < 300,
            "120-rule shared saturation took {shared_ms} ms (must be < 300 ms in release)"
        );
    }
    eprintln!(
        "[120-rule scaling] batch={}ms, shared={}ms, shared_nodes={}, shared_iters={}",
        elapsed_ms,
        shared_ms,
        runner.egraph.total_size(),
        runner.iterations.len()
    );
}

#[test]
fn w1c_rewrite_soundness_regressions() {
    // R3-PRV-05: rw_aead_aad_mismatch_reject must reject unconstrained free variables
    assert_not_proved("(aead_dec k n ad2 (aead_enc k n ad1 m))", "bot");
    assert_proved("(aead_dec k n $str$tag2 (aead_enc k n $str$tag1 m))", "bot");

    // R3-PRV-06: rw_add_mask_elim rejects untyped integer constant `1`; rw_gexp_blind rejects unmatched order ZMod(2)
    assert_not_proved("(sample k $zq$2 (add k 1))", "(sample k $zq$2 k)");
    assert_not_proved("(sample r $zq$2 (gexp k (add r a$t$z$2)))", "(sample r $zq$2 (gexp k r))");
    assert_not_proved(
        "(gmul (pedersen_commit m1$t$z$2 r1$t$z$2) (pedersen_commit m2$t$z$2 r2$t$z$2))",
        "(pedersen_commit (add m1$t$z$2 m2$t$z$2) (add r1$t$z$2 r2$t$z$2))",
    );

    // R3-PRV-07: ZqStar(5) vs ZMod(17) blocked; nested multilinear pairings blocked
    assert_not_proved("(sub (add x$t$s$5 y$t$z$17) y$t$z$17)", "x$t$s$5");
    assert_not_proved(
        "(pairing (pairing (gexp g1 a) g2) g3)",
        "(gexp (pairing (pairing g1 g2) g3) a)",
    );

    // AUD-PRV-49 / AUD-PRV-50: NTT scalar zero and arbitrary untyped values blocked
    assert_not_proved("(ntt 0)", "0");
    assert_not_proved("(intt 0)", "0");
    assert_not_proved("(intt (ntt x_scalar))", "x_scalar");
    assert_not_proved("(ntt (intt x_scalar))", "x_scalar");

    // DEEP-KRN-13 & R3-PRV-11: Unrelated keys / prf_stretch / kem_implicit_reject / empty dist / ro_dom_sep_comm
    assert_not_proved("(tdp_inv td2 (tdp_eval pk1 x))", "x");
    assert_not_proved("(kem_decaps sk2 (kem_encaps pk1 r))", "(kem_ss pk1 r)");
    assert_not_proved("(prf_stretch k x)", "(prg_stretch k x)");
    assert_not_proved("(ro_dom_sep t1 t2 x)", "(ro_dom_sep t2 t1 x)");
    assert_not_proved("(sample s $bits$1 (kem_implicit_reject s ct))", "(sample s $bits$1 s)");
    assert_not_proved("(sample k EmptyDist 0)", "0");
    assert_not_proved("(itree_reject U false_pred)", "(uniform_filt false_pred)");

    // R4-PRV-07: OpaqueCall is effectful — rw_game_dead_assign_elim must NOT drop adversary calls!
    assert_not_proved("(game_let tmp (opaque A_leak (opaque_args sk opaque_nil)) out)", "out");

    // R4-PRV-07: transitive dependent invalidates indep, and negative facts are never dropped at max_facts
    let mut facts = proofoven_rewrite::RelationalFactStore::with_max_facts(16);
    facts.assert_fresh("a").assert_fresh("b").assert_fresh("c");
    facts.assert_dependent("a", "b").assert_dependent("b", "c");
    facts.saturate_datalog();
    assert!(!facts.are_indep(Symbol::from("a"), Symbol::from("c")));

    // R3-PRV-12: expr_to_sexp lowers BitNot to (bnot x), NOT (xor x 1)
    let sp = Span::default();
    let bitnot = Expr::Unary {
        op: proofoven_syntax::UnaryOp::BitNot,
        expr: Box::new(Spanned::new(Expr::Ident("x".to_string()), sp)),
    };
    assert_eq!(expr_to_sexp(&bitnot), "(bnot x)");

    // R3-PRV-14: FiniteDomain::Bits(64) must not wrap 1u64 << 64 to modulus 1
    let empty_env = BTreeMap::new();
    assert!(verify_equiv_finite("0", "1", FiniteDomain::Bits(64), &empty_env).is_err());
    assert!(verify_equiv_finite("(xor 1 2)", "3", FiniteDomain::Zq(3), &empty_env).is_err());
    assert_eq!(
        verify_equiv_finite("(sample k $bits$3 (xor k 5))", "(sample k $bits$3 k)", FiniteDomain::Bits(3), &empty_env)
            .unwrap(),
        (0, 1)
    );

    // KI-02 Part 1: rw_effect_sample_swap commutes independent sample past effect_bind
    let swapped = assert_proved(
        "(effect_bind y (opaque A_call (opaque_args z opaque_nil)) (sample x $bits$128 (pair x y)))",
        "(sample x $bits$128 (effect_bind y (opaque A_call (opaque_args z opaque_nil)) (pair x y)))",
    );
    assert!(swapped.used_rules.contains(&"rw_effect_sample_swap".to_string()));
    assert_not_proved(
        "(effect_bind y (opaque A_call (opaque_args x opaque_nil)) (sample x $bits$128 (pair x y)))",
        "(sample x $bits$128 (effect_bind y (opaque A_call (opaque_args x opaque_nil)) (pair x y)))",
    );
}

#[test]
fn w1p2_27_mul_mask_left_elim_rejects_symbolic_moduli() {
    // W1-P2-27: Symbolic modulus `$zqstar$p` carries a blake3 hash tag; `rw_mul_mask_left_elim`
    // MUST NEVER compute `gcd(2, blake3_hash)` and falsely prove `2 * k === k`!
    for sym in ["$zqstar$p", "$zqstar$q", "$zqstar$n", "$zqstar$modulus_sym"] {
        let lhs = format!("(sample k {sym} (mul 2 k))");
        let rhs = format!("(sample k {sym} k)");
        assert_not_proved(&lhs, &rhs);

        // Even a forged proof trace claiming `rw_mul_mask_left_elim` on a symbolic modulus
        // MUST be rejected by `replay_trace`.
        let forged = RewriteProofTrace {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            steps: vec![proofoven_rewrite::RewriteStep {
                rule_id: "rw_mul_mask_left_elim".to_string(),
                direction: "forward".to_string(),
                before: lhs,
                after: rhs,
            }],
            used_rules: vec!["rw_mul_mask_left_elim".to_string()],
            replayed_valid: false,
            reversed: false,
        };
        assert!(
            replay_trace(&forged).is_err(),
            "replay_trace must reject rw_mul_mask_left_elim on symbolic modulus {sym}"
        );
    }

    // Positive control: concrete modulus `ZqStar(17)` where `gcd(2, 17) == 1` still verifies,
    // while `ZqStar(16)` where `gcd(2, 16) == 2 != 1` is still rejected!
    assert_proved("(sample k $zqstar$17 (mul 2 k))", "(sample k $zqstar$17 k)");
    assert_not_proved("(sample k $zqstar$16 (mul 2 k))", "(sample k $zqstar$16 k)");
}

#[test]
fn g13_symmetric_proof_extraction_reverses_metavar_dropping_rules() {
    // Forward direction: `(sample a $zq$q (sub a a))` ->* `0`
    let g1 = "(sample a $zq$q (sub a a))";
    let g2 = "0";
    let fwd = assert_proved(g1, g2);
    assert!(!fwd.reversed, "forward reduction should not set reversed");
    assert!(!fwd.steps.is_empty());

    // Reverse direction: `0` ->* `(sample a $zq$q (sub a a))` MUST ALSO prove via symmetric
    // reverse extraction (`reversed: true`) with a forward-closed, replay-valid step chain!
    let rev = assert_proved(g2, g1);
    assert!(
        rev.reversed,
        "reverse direction of metavar-dropping rule must set reversed=true"
    );
    assert_eq!(rev.lhs, g2);
    assert_eq!(rev.rhs, g1);
    assert!(!rev.steps.is_empty());
    assert!(
        rev.steps.iter().all(|s| s.direction == "forward"),
        "reversed trace steps must all be forward-closed: {:?}",
        rev.steps
    );

    // Forging a direct backward application of a metavariable-dropping rule (`rw_sub_self`
    // or `rw_dead_sample_elim_zq`) MUST still be rejected by `replay_trace`!
    let forged_backward = RewriteProofTrace {
        lhs: "0".to_string(),
        rhs: "(sub a a)".to_string(),
        steps: vec![RewriteStep {
            rule_id: "rw_sub_self".to_string(),
            direction: "backward".to_string(),
            before: "0".to_string(),
            after: "(sub a a)".to_string(),
        }],
        used_rules: vec!["rw_sub_self".to_string()],
        replayed_valid: false,
        reversed: false,
    };
    assert!(
        replay_trace(&forged_backward).is_err(),
        "replay_trace must reject backward metavar-introducing rw_sub_self"
    );
}

#[test]
fn rt_w14_13_and_25_purity_guards_and_no_zero_zmod() {
    // RT-W14-13: Effectful Sort::Unknown nodes must be rejected on non-linear rules.
    assert_not_proved(
        "(xor (opaque coin opaque_nil) (opaque coin opaque_nil))",
        "0",
    );
    assert_not_proved(
        "(and (opaque coin opaque_nil) (opaque coin opaque_nil))",
        "(opaque coin opaque_nil)",
    );
    assert_not_proved(
        "(xor (aead_enc k n ad m) (aead_enc k n ad m))",
        "0",
    );
    assert_not_proved(
        "(xor (kem_encaps pk r) (kem_encaps pk r))",
        "0",
    );
    assert_not_proved(
        "(xor (tdp_eval pk x) (tdp_eval pk x))",
        "0",
    );
    assert_not_proved(
        "(xor (game_let t x t) (game_let t x t))",
        "0",
    );
    // Pure counterparts continue to succeed (zero false positives).
    assert_proved("(xor x x)", "0");
    assert_proved("(and x x)", "x");

    // RT-W14-25: Concrete modulus 0 must never be accepted or treated as symbolic Z_q.
    assert_eq!(proofoven_rewrite::lang::parse_var_type_tag("x$t$z$0"), None);
    assert_eq!(proofoven_rewrite::lang::parse_var_type_tag("x$t$s$0"), None);
    assert!(!proofoven_rewrite::lang::DomainSize::Concrete(0).is_symbolic());
    assert!(!proofoven_rewrite::lang::DomainSize::Concrete(0).is_positive_or_symbolic());
    let sym_dom = proofoven_rewrite::lang::parse_dist_token("$zq$q").unwrap();
    if let proofoven_rewrite::lang::DomainType::ZMod(q) = sym_dom {
        assert_ne!(q, proofoven_rewrite::lang::DomainSize::Concrete(0));
        assert!(q.is_symbolic());
    } else {
        panic!("expected ZMod for $zq$q, got {sym_dom:?}");
    }
}

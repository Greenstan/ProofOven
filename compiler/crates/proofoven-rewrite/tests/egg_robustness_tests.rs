use proofoven_rewrite::{
    alpha_equiv, alpha_normalize, check_domain_split, check_secret_escape, expr_to_sexp,
    is_registered_rule, parse_expr, prove_equiv, replay_trace, rule_manifest, verify_equiv_finite,
    EggBudget, EquivOutcome, FiniteDomain, RewriteProofTrace, RewriteStep, RewriteStratum, Val,
};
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
    let t1 = assert_proved("(sample k U (xor k m))", "(sample k U k)");
    assert!(t1.used_rules.contains(&"rw_otp_mask_elim".to_string()));

    // Commuted OTP: `(sample k U (xor m k))` needs S1 `rw_xor_comm` + S2 `rw_otp_mask_elim`
    let t2 = assert_proved("(sample k U (xor m k))", "(sample k U k)");
    assert!(t2.used_rules.contains(&"rw_otp_mask_elim".to_string()));

    // Vigenère / modular OTP / Shamir blinding
    let t3 = assert_proved("(sample k Zq (add k m))", "(sample k Zq k)");
    assert!(t3.used_rules.contains(&"rw_add_mask_elim".to_string()));

    // ElGamal / DDH re-randomization
    let t4 = assert_proved("(sample r Zq (gexp g (add r x)))", "(sample r Zq (gexp g r))");
    assert!(t4.used_rules.contains(&"rw_gexp_blind".to_string()));

    // Commuted ElGamal blinding `(add x r)`
    let t5 = assert_proved("(sample r Zq (gexp g (add x r)))", "(sample r Zq (gexp g r))");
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
    let t_dead_u = assert_proved("(sample k U m)", "m");
    assert!(t_dead_u.used_rules.contains(&"rw_dead_sample_elim".to_string()));
    let t_dead_zq = assert_proved("(sample k Zq m)", "m");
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
    assert_not_proved("(sample k U (xor k k))", "(sample k U k)");
    // Note: `(sample k U (xor k k))` IS soundly equal to `0`.
    assert_proved("(sample k U (xor k k))", "0");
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
    let t_orig = assert_proved("(sample k U (xor k m))", "(sample k U k)");
    let t_ren = assert_proved("(sample x_99 U (xor x_99 m))", "(sample z_42 U z_42)");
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
    };
    assert!(replay_trace(&forged_back_otp).is_err());

    // 6) Mutated valid OTP trace claiming `(sample k U m)`
    let valid_otp = assert_proved("(sample k U (xor k m))", "(sample k U k)");
    let mut bad_otp = valid_otp.clone();
    bad_otp.rhs = "(sample k U m)".to_string();
    bad_otp.steps.last_mut().unwrap().after = "(sample k U m)".to_string();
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
    assert!(manifest.len() >= 24, "expected >= 24 rules, got {}", manifest.len());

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

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use proofoven_ir::threat::{
    parse_structured_threat, AdversaryClass, IdealizedModel, ThreatAdaptivity, ThreatMode,
    ThreatThreshold,
};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, OvenVerdict};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("resolve repo root from CARGO_MANIFEST_DIR")
        .to_path_buf()
}

fn codes(diags: &[DiagnosticEnvelope]) -> Vec<&str> {
    diags.iter().map(|d| d.code.as_str()).collect()
}

fn collect_oven_files(dir: &Path, skip_audit: bool, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            if skip_audit && p.file_name().and_then(|n| n.to_str()) == Some("audit") {
                continue;
            }
            collect_oven_files(&p, skip_audit, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("oven") {
            let fname = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if skip_audit && (fname.starts_with("mf08") || fname.starts_with("mf09")) {
                continue;
            }
            out.push(p);
        }
    }
}

fn collect_md_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_md_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("md") {
            out.push(p);
        }
    }
}

fn extract_doc_threat_lines(md: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_code_block = false;
    for line in md.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("```") {
            in_code_block = !in_code_block;
            continue;
        }
        if !in_code_block {
            continue;
        }
        let rest = if let Some(r) = trimmed.strip_prefix("threat:") {
            Some(r)
        } else if let Some(r) = trimmed.strip_prefix("threat ") {
            Some(r)
        } else {
            None
        };
        if let Some(r) = rest {
            let clean = r.split("//").next().unwrap_or(r).trim();
            if !clean.is_empty() && !clean.contains("...") {
                out.push(clean.to_string());
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 1. Structured Threat Model Parsing: 100% Corpus Parity & Field Extraction
// ---------------------------------------------------------------------------

#[test]
fn corpus_all_valid_threats_and_decreases_pass_cleanly() {
    let root = repo_root();
    let mut oven_files = Vec::new();
    collect_oven_files(&root.join("tests"), true, &mut oven_files);
    collect_oven_files(&root.join("benchmarks"), true, &mut oven_files);
    collect_oven_files(
        &root.join("compiler/crates/proofoven-eval/stdlib"),
        true,
        &mut oven_files,
    );

    assert!(
        oven_files.len() >= 50,
        "expected at least 50 corpus .oven files, found {}",
        oven_files.len()
    );

    let mut distinct_threats: BTreeSet<String> = BTreeSet::new();
    let mut invalid_threats: Vec<(String, String, String)> = Vec::new();
    let mut false_pos_decreases: Vec<(String, String)> = Vec::new();
    let mut false_pos_parties: Vec<(String, String)> = Vec::new();

    for path in &oven_files {
        let src = fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        let Ok(ast) = proofoven_syntax::parse(&src) else {
            // Skip intentional syntax-error fixtures in phase01/syntax etc.
            continue;
        };
        let res = lower_and_check(ast);
        for p in &res.ir.proto_items {
            if let Some(t) = &p.threat {
                distinct_threats.insert(t.clone());
            }
        }
        for t in &res.ir.theorem_items {
            if let Some(th) = &t.threat {
                distinct_threats.insert(th.clone());
            }
        }
        for d in &res.diagnostics {
            let rel = path
                .strip_prefix(&root)
                .unwrap_or(path)
                .display()
                .to_string();
            if d.code == "E_THREAT_INVALID" {
                invalid_threats.push((rel, d.code.clone(), d.message.clone()));
            } else if d.code == "E_LEAN_TERMINATION_UNPROVED" {
                false_pos_decreases.push((rel, d.message.clone()));
            } else if d.code == "E_ADEQ_UNKNOWN_PARTY"
                && !rel.contains("mutant")
                && !rel.contains("invalid")
            {
                false_pos_parties.push((rel, d.message.clone()));
            }
        }
    }

    // Also validate all code-block `threat` lines across `docs/`.
    let mut doc_files = Vec::new();
    collect_md_files(&root.join("docs"), &mut doc_files);
    for doc_path in &doc_files {
        let md = fs::read_to_string(doc_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", doc_path.display()));
        for th in extract_doc_threat_lines(&md) {
            distinct_threats.insert(th.clone());
            if let Err(err) = parse_structured_threat(&th) {
                invalid_threats.push((
                    doc_path
                        .strip_prefix(&root)
                        .unwrap_or(doc_path)
                        .display()
                        .to_string(),
                    th,
                    err.message,
                ));
            }
        }
    }

    assert!(
        distinct_threats.len() >= 45,
        "expected >= 45 distinct valid corpus threat strings, found {}",
        distinct_threats.len()
    );
    assert!(
        invalid_threats.is_empty(),
        "legitimate corpus threats failed parse_structured_threat: {:#?}",
        invalid_threats
    );
    assert!(
        false_pos_decreases.is_empty(),
        "legitimate corpus files triggered E_LEAN_TERMINATION_UNPROVED: {:#?}",
        false_pos_decreases
    );
    assert!(
        false_pos_parties.is_empty(),
        "legitimate corpus files triggered E_ADEQ_UNKNOWN_PARTY: {:#?}",
        false_pos_parties
    );
}

#[test]
fn structured_threat_parses_all_canonical_forms_and_extracts_fields() {
    let p1 = parse_structured_threat("malicious static (1-of-2, PPT) in ROM(H)")
        .expect("parse malicious static (1-of-2, PPT) in ROM(H)");
    assert_eq!(p1.corruption_modes, vec![ThreatMode::Malicious]);
    assert_eq!(p1.adaptivity, Some(ThreatAdaptivity::Static));
    assert_eq!(p1.adversary_class, Some(AdversaryClass::Ppt));
    assert_eq!(
        p1.threshold,
        Some(ThreatThreshold::Concrete {
            corrupt: 1,
            total: 2
        })
    );
    assert_eq!(p1.mobile_threshold, None);
    assert_eq!(p1.models, vec![(IdealizedModel::Rom, "H".to_string())]);
    assert_eq!(p1.label, None);

    let p2 = parse_structured_threat("Mobile(threshold: 2)").expect("parse Mobile(threshold: 2)");
    assert_eq!(p2.corruption_modes, vec![ThreatMode::Mobile]);
    assert_eq!(p2.adaptivity, Some(ThreatAdaptivity::Mobile));
    assert_eq!(p2.mobile_threshold, Some(2));

    let p3 = parse_structured_threat("malicious (PPT) in AGM(G), ROM(H)")
        .expect("parse multi-model threat");
    assert_eq!(
        p3.models,
        vec![
            (IdealizedModel::Agm, "G".to_string()),
            (IdealizedModel::Rom, "H".to_string()),
        ]
    );

    let p4 = parse_structured_threat("chosen-ciphertext adversary (QPT) in QROM(H)")
        .expect("parse QROM threat");
    assert_eq!(p4.corruption_modes, vec![ThreatMode::ChosenCiphertext]);
    assert_eq!(p4.adversary_class, Some(AdversaryClass::Qpt));
    assert_eq!(p4.models, vec![(IdealizedModel::Qrom, "H".to_string())]);

    let p5 = parse_structured_threat(
        "malicious static (t-of-n, PPT) in GGM(G) label \"custom study\"",
    )
    .expect("parse threat with explicit label");
    assert_eq!(
        p5.threshold,
        Some(ThreatThreshold::Symbolic {
            corrupt: "t".to_string(),
            total: "n".to_string()
        })
    );
    assert_eq!(p5.models, vec![(IdealizedModel::Ggm, "G".to_string())]);
    assert_eq!(p5.label.as_deref(), Some("custom study"));

    let p6 = parse_structured_threat("unbounded passive (t_corr < threshold)")
        .expect("parse Shamir threshold inequality");
    assert_eq!(p6.adversary_class, Some(AdversaryClass::Unbounded));
    assert_eq!(p6.corruption_modes, vec![ThreatMode::SemiHonest]);
    assert_eq!(
        p6.threshold,
        Some(ThreatThreshold::Inequality {
            lhs: "t_corr".to_string(),
            op: "<".to_string(),
            rhs: "threshold".to_string(),
        })
    );

    // Additional valid forms across corpus and stdlib
    for valid in [
        "IND-EAV eavesdropper (PPT)",
        "Mobile",
        "Mobile(2)",
        "Mobile(t)",
        "Mobile(threshold: t)",
        "Covert(eps)",
        "Adaptive(t)",
        "SemiHonest",
        "Byzantine",
        "QPT",
        "PPT",
        "Unbounded",
        "PPT in ROM(H)",
        "PPT in AGM(G)",
        "PPT in GGM(G)",
        "active_mitm",
        "concurrent_ros",
        "sequential",
        "depth_bounded_parallel (depth < delay_T)",
        "device-independent quantum eavesdropper (QPT)",
        "honest-but-curious storage server (PPT)",
        "malicious evaluator (PPT, depth < T)",
        "malicious algebraic adversary (PPT) in AGM(G)",
        "quantum active intercept-resend (QPT)",
        "quantum counterfeiter (QPT, 1-to-2 banknote forgery)",
        "quantum pirate splitter (QPT, 1-to-2 piracy game)",
        "query-bounded distinguisher (q_e, q_p)",
        "soundness adversary for false statement (x not in L, PPT)",
        "unbounded quantum passive",
    ] {
        parse_structured_threat(valid)
            .unwrap_or_else(|e| panic!("expected '{valid}' to parse cleanly, got: {e}"));
    }
}

// ---------------------------------------------------------------------------
// 2. Negative Threat Cases: E_THREAT_INVALID + Did-You-Mean Suggestions
// ---------------------------------------------------------------------------

#[test]
fn invalid_threats_emit_e_threat_invalid_with_suggestions() {
    // Direct unit checks on parse_structured_threat
    let err_banana = parse_structured_threat("banana").expect_err("banana must fail");
    assert_eq!(err_banana.bad_token.as_deref(), Some("banana"));

    let err_elephant =
        parse_structured_threat("banana elephant").expect_err("banana elephant must fail");
    assert_eq!(err_elephant.bad_token.as_deref(), Some("banana"));

    let err_mf08 = parse_structured_threat("malicous stattic (1-of-2, PTT)")
        .expect_err("mf08 threat must fail");
    assert_eq!(err_mf08.bad_token.as_deref(), Some("malicous"));
    assert_eq!(err_mf08.suggestion.as_deref(), Some("malicious"));

    let err_ptt =
        parse_structured_threat("ptt (1-of-2, malicous)").expect_err("ptt threat must fail");
    assert_eq!(err_ptt.bad_token.as_deref(), Some("ptt"));
    assert_eq!(err_ptt.suggestion.as_deref(), Some("PPT"));

    let err_paren_typo = parse_structured_threat("malicious static (1-of-2, PTT)")
        .expect_err("PTT inside parens must fail");
    assert_eq!(err_paren_typo.bad_token.as_deref(), Some("PTT"));
    assert_eq!(err_paren_typo.suggestion.as_deref(), Some("PPT"));

    let err_paren_malicous = parse_structured_threat("PPT (1-of-2, malicous)")
        .expect_err("malicous inside parens must fail");
    assert_eq!(err_paren_malicous.bad_token.as_deref(), Some("malicous"));
    assert_eq!(err_paren_malicous.suggestion.as_deref(), Some("malicious"));

    let err_romm = parse_structured_threat("malicious static (1-of-2, PPT) in ROMM(H)")
        .expect_err("ROMM(H) must fail");
    assert_eq!(err_romm.bad_token.as_deref(), Some("ROMM"));
    assert_eq!(err_romm.suggestion.as_deref(), Some("ROM"));

    let err_rom_no_arg = parse_structured_threat("malicious static (1-of-2, PPT) in ROM")
        .expect_err("ROM without arg must fail");
    assert_eq!(err_rom_no_arg.bad_token.as_deref(), Some("ROM"));

    let err_rom_empty = parse_structured_threat("malicious static (1-of-2, PPT) in ROM()")
        .expect_err("ROM() must fail");
    assert!(err_rom_empty.message.contains("non-empty"));

    let err_contra_modes = parse_structured_threat("malicious semi-honest")
        .expect_err("contradictory modes must fail");
    assert!(err_contra_modes.message.contains("contradictory"));

    let err_contra_adapt = parse_structured_threat("malicious static adaptive (PPT)")
        .expect_err("contradictory adaptivity must fail");
    assert!(err_contra_adapt.message.contains("contradictory"));

    let err_contra_class = parse_structured_threat("malicious (PPT, QPT)")
        .expect_err("contradictory adversary class must fail");
    assert!(err_contra_class.message.contains("contradictory"));

    // End-to-end IR checking across Protocol, Theorem, and Lemma
    let src = r#"
level L2

protocol BadProto
  parties: A, B
  threat malicious static (1-of-2, PTT) in ROMM(H)
:
  round 1:
    A -> B: 1

lemma bad_lemma
  threat malicious semi-honest
  claim: G0 ~=_c G1
  bound: 0
proof:
  G0 ~> G1 by egg

theorem bad_thm
  threat banana elephant
  claim: G0 ~=_c G1
  bound: 0
proof:
  G0 ~> G1 by egg
"#;
    let ast = proofoven_syntax::parse(src).expect("parse invalid threat program");
    let res = lower_and_check(ast);
    let threat_diags: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_THREAT_INVALID")
        .collect();
    assert_eq!(
        threat_diags.len(),
        3,
        "expected E_THREAT_INVALID on Protocol, Lemma, and Theorem, got: {:?}",
        res.diagnostics
    );
    for d in threat_diags {
        assert_eq!(d.verdict_impact, OvenVerdict::Raw);
    }
}

// ---------------------------------------------------------------------------
// 3. Mobile(threshold: k) Bounds Validation (PRO-01)
// ---------------------------------------------------------------------------

#[test]
fn mobile_threshold_bounds_emit_e_adeq_threat_party_count() {
    let over_cap = r#"
level L2
protocol OverMobile
  parties: A, B
  threat: Mobile(threshold: 999)
:
  round 1:
    A -> B: 1
  on_heal(v):
    r <-$ Z_q
"#;
    let res_over = lower_and_check(proofoven_syntax::parse(over_cap).expect("parse over_cap"));
    let diag = res_over
        .diagnostics
        .iter()
        .find(|d| d.code == "E_ADEQ_THREAT_PARTY_COUNT")
        .unwrap_or_else(|| {
            panic!(
                "expected E_ADEQ_THREAT_PARTY_COUNT for Mobile(threshold: 999), got: {:?}",
                res_over.diagnostics
            )
        });
    assert_eq!(diag.verdict_impact, OvenVerdict::Underbaked);
    assert!(
        !codes(&res_over.diagnostics).contains(&"E_THREAT_INVALID"),
        "Mobile(threshold: 999) is syntactically valid and must emit E_ADEQ_THREAT_PARTY_COUNT, not E_THREAT_INVALID"
    );

    // Zero threshold -> E_ADEQ_THREAT_PARTY_COUNT
    let zero_thresh = r#"
level L2
protocol ZeroMobile
  parties: A, B
  threat: Mobile(threshold: 0)
:
  round 1:
    A -> B: 1
  on_heal(v):
    r <-$ Z_q
"#;
    let res_zero =
        lower_and_check(proofoven_syntax::parse(zero_thresh).expect("parse zero_thresh"));
    assert!(
        codes(&res_zero.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "expected E_ADEQ_THREAT_PARTY_COUNT for Mobile(threshold: 0), got: {:?}",
        res_zero.diagnostics
    );

    // Exceeding cohort-only capacity -> E_ADEQ_THREAT_PARTY_COUNT
    let over_cohort = r#"
level L2
protocol CohortMobileOver
  threat: Mobile(threshold: 5)
:
  cohort Validators(3, threshold: 1)
  on_heal(v):
    r <-$ Z_q
"#;
    let res_cohort =
        lower_and_check(proofoven_syntax::parse(over_cohort).expect("parse over_cohort"));
    assert!(
        codes(&res_cohort.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "expected E_ADEQ_THREAT_PARTY_COUNT for Mobile(threshold: 5) on 3-node cohort, got: {:?}",
        res_cohort.diagnostics
    );

    // Audit repro `tests/audit/audit-4/mob.oven`
    let mob_src = fs::read_to_string(repo_root().join("tests/audit/audit-4/mob.oven"))
        .expect("read tests/audit/audit-4/mob.oven");
    let res_mob = lower_and_check(proofoven_syntax::parse(&mob_src).expect("parse mob.oven"));
    assert!(
        codes(&res_mob.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "expected E_ADEQ_THREAT_PARTY_COUNT on mob.oven, got: {:?}",
        res_mob.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 4. Spec 15 Must-Fail Fixtures (mf08, mf09) & Functionality Parties (PRO-04)
// ---------------------------------------------------------------------------

#[test]
fn spec15_mf08_emits_threat_invalid_and_unknown_functionality_parties() {
    let mf08_path = repo_root()
        .join("specs/15-semantic-core-and-security-notions/fixtures/must_fail/mf08_typos_and_undefined.oven");
    let src = fs::read_to_string(&mf08_path).expect("read mf08");
    let ast = proofoven_syntax::parse(&src).expect("parse mf08");
    let res = lower_and_check(ast);

    assert!(
        codes(&res.diagnostics).contains(&"E_THREAT_INVALID"),
        "mf08 must emit E_THREAT_INVALID for `malicous stattic (1-of-2, PTT)`, got: {:?}",
        res.diagnostics
    );

    let unknown_parties: Vec<&str> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_ADEQ_UNKNOWN_PARTY")
        .map(|d| d.message.as_str())
        .collect();
    assert!(
        unknown_parties.iter().any(|m| m.contains("'Zed'")),
        "mf08 must emit E_ADEQ_UNKNOWN_PARTY for 'Zed', got: {:?}",
        res.diagnostics
    );
    assert!(
        unknown_parties.iter().any(|m| m.contains("'Quux'")),
        "mf08 must emit E_ADEQ_UNKNOWN_PARTY for 'Quux', got: {:?}",
        res.diagnostics
    );
}

#[test]
fn spec15_mf09_emits_threat_invalid_for_threat_banana() {
    let mf09_path = repo_root()
        .join("specs/15-semantic-core-and-security-notions/fixtures/must_fail/mf09_threat_nonsense.oven");
    let src = fs::read_to_string(&mf09_path).expect("read mf09");
    let ast = proofoven_syntax::parse(&src).expect("parse mf09");
    let res = lower_and_check(ast);

    let threat_errs: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_THREAT_INVALID")
        .collect();
    assert_eq!(
        threat_errs.len(),
        2,
        "mf09 must emit E_THREAT_INVALID for both protocol and theorem `threat banana`, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn pro04_functionality_and_protocol_corrupt_heal_party_labels_validated() {
    // Audit repro `tests/audit/audit-4/f2.oven`:
    // functionality F (parties: A, B) uses Z, Q; protocol P uses on corrupt(ZZ), on input(AA, ...)
    let f2_src = fs::read_to_string(repo_root().join("tests/audit/audit-4/f2.oven"))
        .expect("read f2.oven");
    let res_f2 = lower_and_check(proofoven_syntax::parse(&f2_src).expect("parse f2.oven"));
    let unknown_msgs: Vec<&str> = res_f2
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_ADEQ_UNKNOWN_PARTY")
        .map(|d| d.message.as_str())
        .collect();
    for expected_bad in ["'Z'", "'Q'", "'ZZ'", "'AA'"] {
        assert!(
            unknown_msgs.iter().any(|m| m.contains(expected_bad)),
            "expected E_ADEQ_UNKNOWN_PARTY for {expected_bad} in f2.oven, got: {:?}",
            unknown_msgs
        );
    }

    // `on heal(BadParty)` must fail, while formal parameter `on_heal(member)` and valid `on heal(A)` pass
    let heal_src = r#"
level L2
protocol HealCheck
  parties: A, B
  threat: Mobile(threshold: 1)
:
  round 1:
    A -> B: 1
  on heal(Zed):
    r <-$ Z_q
"#;
    let res_heal = lower_and_check(proofoven_syntax::parse(heal_src).expect("parse heal_src"));
    assert!(
        res_heal
            .diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_UNKNOWN_PARTY" && d.message.contains("'Zed'")),
        "expected E_ADEQ_UNKNOWN_PARTY for `on heal(Zed)`, got: {:?}",
        res_heal.diagnostics
    );

    let formal_heal_src = r#"
level L2
protocol FormalHealOk
  parties: Alice, Bob
  threat: Mobile(threshold: 1)
:
  round 1:
    Alice -> Bob: 1
  on_heal(member):
    r <-$ Z_q
    rk = SHA256(r || member)
"#;
    let res_formal =
        lower_and_check(proofoven_syntax::parse(formal_heal_src).expect("parse formal_heal_src"));
    assert!(
        !codes(&res_formal.diagnostics).contains(&"E_ADEQ_UNKNOWN_PARTY"),
        "formal lowercase `on_heal(member)` parameter must not emit E_ADEQ_UNKNOWN_PARTY, got: {:?}",
        res_formal.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 5. Real `decreases` Measure Validation (DCL-22)
// ---------------------------------------------------------------------------

#[test]
fn decreases_rejects_bogus_non_decreasing_and_l3_missing() {
    // 1. Undeclared measure identifier `decreases bogus` (rejected at ALL levels, including L1 and L3)
    for lvl in ["L1", "L3"] {
        let src = format!(
            "level {lvl}\nfn fact(n) decreases bogus:\n  return fact(n)\n"
        );
        let res = lower_and_check(proofoven_syntax::parse(&src).expect("parse bogus decreases"));
        let diag = res
            .diagnostics
            .iter()
            .find(|d| d.code == "E_LEAN_TERMINATION_UNPROVED")
            .unwrap_or_else(|| {
                panic!(
                    "expected E_LEAN_TERMINATION_UNPROVED at {lvl} for `decreases bogus`, got: {:?}",
                    res.diagnostics
                )
            });
        assert_eq!(diag.verdict_impact, OvenVerdict::Underbaked);
    }

    // 2. Audit repro `tests/audit/verify/dec.oven`
    let dec_src = fs::read_to_string(repo_root().join("tests/audit/verify/dec.oven"))
        .expect("read dec.oven");
    let res_dec = lower_and_check(proofoven_syntax::parse(&dec_src).expect("parse dec.oven"));
    assert!(
        codes(&res_dec.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "dec.oven must emit E_LEAN_TERMINATION_UNPROVED, got: {:?}",
        res_dec.diagnostics
    );

    // 3. Unchanged recursive argument `loop_inf(n)` -> E_LEAN_TERMINATION_UNPROVED
    let unchanged = r#"
level L1
fn loop_inf(n) decreases n:
  return loop_inf(n)
"#;
    let res_unch = lower_and_check(proofoven_syntax::parse(unchanged).expect("parse loop_inf"));
    assert!(
        codes(&res_unch.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "unchanged recursive arg must emit E_LEAN_TERMINATION_UNPROVED, got: {:?}",
        res_unch.diagnostics
    );

    // 4. Growing recursive argument `grow(n + 1)` -> E_LEAN_TERMINATION_UNPROVED
    let growing = r#"
level L2
fn grow(n) decreases n:
  return grow(n + 1)
"#;
    let res_grow = lower_and_check(proofoven_syntax::parse(growing).expect("parse grow"));
    assert!(
        codes(&res_grow.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "growing recursive arg must emit E_LEAN_TERMINATION_UNPROVED, got: {:?}",
        res_grow.diagnostics
    );

    // 5. Subtracting zero `n - 0` or dividing by 1 `n / 1` -> E_LEAN_TERMINATION_UNPROVED
    let zero_sub = r#"
level L2
fn zero_sub(n) decreases n:
  if n == 0:
    return 0
  return zero_sub(n - 0)
"#;
    let res_zsub = lower_and_check(proofoven_syntax::parse(zero_sub).expect("parse zero_sub"));
    assert!(
        codes(&res_zsub.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "`n - 0` does not strictly decrease `n`, got: {:?}",
        res_zsub.diagnostics
    );

    // 6. Constant measure `decreases 1` -> E_LEAN_TERMINATION_UNPROVED
    let const_meas = r#"
level L2
fn const_m(n) decreases 1:
  if n == 0:
    return 0
  return const_m(n - 1)
"#;
    let res_cm = lower_and_check(proofoven_syntax::parse(const_meas).expect("parse const_m"));
    assert!(
        codes(&res_cm.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "constant measure `decreases 1` must emit E_LEAN_TERMINATION_UNPROVED, got: {:?}",
        res_cm.diagnostics
    );

    // 7. Directly recursive function at L3 without `decreases` -> E_LEAN_TERMINATION_UNPROVED
    let l3_missing = r#"
level L3
fn fact_no_dec(n: Nat) -> Nat:
  if n == 0:
    return 1
  return n * fact_no_dec(n - 1)
"#;
    let res_l3 = lower_and_check(proofoven_syntax::parse(l3_missing).expect("parse l3_missing"));
    assert!(
        codes(&res_l3.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "L3 directly recursive fn without `decreases` must emit E_LEAN_TERMINATION_UNPROVED, got: {:?}",
        res_l3.diagnostics
    );

    // Same function at L1 without `decreases` is allowed (optional at L0-L2).
    let l1_missing = l3_missing.replace("level L3", "level L1");
    let res_l1 = lower_and_check(proofoven_syntax::parse(&l1_missing).expect("parse l1_missing"));
    assert!(
        !codes(&res_l1.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "L1 directly recursive fn without `decreases` should pass, got: {:?}",
        res_l1.diagnostics
    );
}

#[test]
fn decreases_accepts_valid_measures_and_turing_control_flow_fixture() {
    let valid_src = r#"
level L3

fn gcd_euclid(a: Nat, b: Nat) -> Nat decreases b:
  if b == 0:
    return a
  else:
    return gcd_euclid(b, a % b)

fn fact(n: Nat) -> Nat decreases n:
  if n == 0:
    return 1
  else:
    return n * fact(n - 1)

fn halve(n: Nat) -> Nat decreases n:
  if n <= 1:
    return 0
  return 1 + halve(n / 2)

fn bit_count(n: Nat) -> Nat decreases n:
  if n == 0:
    return 0
  return 1 + bit_count(n >> 1)

fn sum_slice(xs) decreases len(xs):
  if len(xs) == 0:
    return 0
  return xs[0] + sum_slice(xs[1..])

fn countdown_local(n: Nat) -> Nat decreases n:
  if n == 0:
    return 0
  next = n - 1
  return countdown_local(next)

fn ack(m: Nat, n: Nat) -> Nat decreases (m, n):
  if m == 0:
    return n + 1
  if n == 0:
    return ack(m - 1, 1)
  return ack(m - 1, ack(m, n - 1))

fn scan_range(lo: Nat, hi: Nat) -> Nat decreases hi - lo:
  if lo >= hi:
    return 0
  return 1 + scan_range(lo + 1, hi)
"#;
    let res = lower_and_check(proofoven_syntax::parse(valid_src).expect("parse valid_src"));
    assert!(
        !codes(&res.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "all valid decreases functions must pass without E_LEAN_TERMINATION_UNPROVED, got: {:?}",
        res.diagnostics
    );

    // Verify `tests/phase01/syntax/02_control_flow_turing.oven` passes cleanly
    let turing_src =
        fs::read_to_string(repo_root().join("tests/phase01/syntax/02_control_flow_turing.oven"))
            .expect("read 02_control_flow_turing.oven");
    let res_turing =
        lower_and_check(proofoven_syntax::parse(&turing_src).expect("parse 02_control_flow_turing"));
    assert!(
        !codes(&res_turing.diagnostics).contains(&"E_LEAN_TERMINATION_UNPROVED"),
        "02_control_flow_turing.oven must pass with 0 E_LEAN_TERMINATION_UNPROVED, got: {:?}",
        res_turing.diagnostics
    );
}

#[test]
fn audit_repro_fixtures_emit_expected_threat_diagnostics() {
    let root = repo_root();

    for rel in [
        "tests/audit/audit-4/t1.oven",
        "tests/audit/audit-4/t3.oven",
        "tests/audit/audit-4/t9.oven",
        "tests/audit/audit-4/th.oven",
        "tests/audit/audit-5/t_sloppy.oven",
    ] {
        let src = fs::read_to_string(root.join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let ast = proofoven_syntax::parse(&src).unwrap_or_else(|e| panic!("parse {rel}: {e:?}"));
        let res = lower_and_check(ast);
        assert!(
            codes(&res.diagnostics).contains(&"E_THREAT_INVALID"),
            "expected E_THREAT_INVALID on {rel}, got: {:?}",
            res.diagnostics
        );
    }

    // `t4.oven` has valid threat syntax (`semi-honest (3-of-2, PPT)`) -> E_ADEQ_THREAT_PARTY_COUNT
    let t4_src = fs::read_to_string(root.join("tests/audit/audit-4/t4.oven")).expect("read t4");
    let res_t4 = lower_and_check(proofoven_syntax::parse(&t4_src).expect("parse t4"));
    assert!(
        codes(&res_t4.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "expected E_ADEQ_THREAT_PARTY_COUNT on t4.oven, got: {:?}",
        res_t4.diagnostics
    );
    assert!(
        !codes(&res_t4.diagnostics).contains(&"E_THREAT_INVALID"),
        "t4.oven should not emit E_THREAT_INVALID, got: {:?}",
        res_t4.diagnostics
    );

    // `audit-1/onheal.oven` has valid `parties: A`, `Mobile(threshold: 1)`, `on heal(A)` -> clean!
    let onheal_src =
        fs::read_to_string(root.join("tests/audit/audit-1/onheal.oven")).expect("read onheal");
    let res_onheal = lower_and_check(proofoven_syntax::parse(&onheal_src).expect("parse onheal"));
    assert!(
        res_onheal.diagnostics.is_empty(),
        "audit-1/onheal.oven should pass cleanly, got: {:?}",
        res_onheal.diagnostics
    );
}


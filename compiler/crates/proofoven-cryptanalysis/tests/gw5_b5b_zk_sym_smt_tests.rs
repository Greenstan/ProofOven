#![forbid(unsafe_code)]

use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::smt_z3::{
    find_z3_binary, smt_check_bound_violation, smt_check_replay, SmtOutcome,
};
use proofoven_cryptanalysis::symmetric_trails::{
    analyze_boomerang_bct, search_division_property, BoomerangCipher, DivisionCipher, PRESENT_SBOX,
};
use proofoven_cryptanalysis::zk_detectors::{
    ConcurrentRosDetector, UnderConstrainedCircuitDetector,
};
use proofoven_ir::{lower_and_check, TypedIr};
use proofoven_syntax::{parse, SourceFile};

fn parse_and_lower(src: &str) -> (SourceFile, TypedIr) {
    let ast = parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

// ============================================================================
// 1. FAM-33: smt_z3.rs (Kimi:RT-6-13, Kimi:RT-6-18)
// ============================================================================

#[cfg(unix)]
mod smt_fail_closed_tests {
    use proofoven_cryptanalysis::smt_z3::run_z3_smt2_with_binary;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::Duration;

    static MOCK_COUNTER: AtomicU64 = AtomicU64::new(0);

    struct MockZ3 {
        path: PathBuf,
    }

    impl MockZ3 {
        fn new(body: &str) -> Self {
            let id = MOCK_COUNTER.fetch_add(1, Ordering::Relaxed);
            let pid = std::process::id();
            let path = std::env::temp_dir().join(format!("oven_gw5_b5b_mock_z3_{pid}_{id}.sh"));
            let script = format!("#!/bin/sh\n{body}\n");
            fs::write(&path, script).expect("write mock z3");
            let mut perms = fs::metadata(&path).expect("metadata").permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&path, perms).expect("chmod");
            Self { path }
        }
    }

    impl Drop for MockZ3 {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.path);
        }
    }

    #[test]
    fn rt_6_13_parse_smt_outcome_fails_closed_on_case_insensitive_errors_and_malformed_output() {
        let cases = [
            ("uppercase_error", "printf 'unsat\\n(ERROR \"bad syntax\")\\n'\nexit 0"),
            ("lowercase_error", "printf 'unsat\\n(error \"model is not available\")\\n'\nexit 0"),
            ("parse_error", "printf 'Parse error on line 1\\nunsat\\n'\nexit 0"),
            ("error_prefix", "printf 'ERROR: unsupported logic\\n'\nexit 0"),
            ("unsat_with_model", "printf 'unsat\\n((x 1))\\n'\nexit 0"),
            ("double_verdict", "printf 'sat\\nunsat\\n'\nexit 0"),
            ("stderr_diag", "echo unsat\necho 'WARNING: incomplete' >&2\nexit 0"),
            ("no_verdict", "printf '((x 1))\\n'\nexit 0"),
            ("nonzero_exit", "echo unsat\nexit 1"),
        ];

        for (label, body) in cases {
            let mock = MockZ3::new(body);
            let res = run_z3_smt2_with_binary(&mock.path, "(check-sat)\n", Duration::from_secs(2));
            assert!(
                res.is_err(),
                "case `{label}` must fail closed with Err, got: {res:?}"
            );
        }
    }

    #[test]
    fn rt_6_13_clean_unsat_and_sat_with_model_still_succeed() {
        let unsat = MockZ3::new("printf 'unsat\\n'\nexit 0");
        assert_eq!(
            run_z3_smt2_with_binary(&unsat.path, "(check-sat)\n", Duration::from_secs(2)),
            Ok(proofoven_cryptanalysis::smt_z3::SmtOutcome::Unsat)
        );

        let sat = MockZ3::new("printf 'sat\\n((x 1))\\n'\nexit 0");
        assert!(matches!(
            run_z3_smt2_with_binary(&sat.path, "(check-sat)\n", Duration::from_secs(2)),
            Ok(proofoven_cryptanalysis::smt_z3::SmtOutcome::Sat(s)) if s.contains("((x 1))")
        ));
    }
}

#[test]
fn rt_6_18_live_z3_replay_and_bound_violation_handle_unsat_cleanly() {
    if find_z3_binary().is_none() {
        return;
    }
    assert!(matches!(smt_check_replay(false), Ok(SmtOutcome::Sat(_))));
    assert_eq!(smt_check_replay(true), Ok(SmtOutcome::Unsat));
    assert!(matches!(
        smt_check_bound_violation(1, 4, 0, 1),
        Ok(SmtOutcome::Sat(_))
    ));
    assert_eq!(smt_check_bound_violation(0, 1, 1, 4), Ok(SmtOutcome::Unsat));
}

// ============================================================================
// 2. FAM-30: zk_detectors.rs
// ============================================================================

#[test]
fn opus_rt_3_3_good_iszero_auxiliary_freedom_is_not_flagged() {
    let good = r#"
level L1
zk_tx GoodIsZero(x: Field, out: Field)
  private: (inv: Field)
  require:
    out == 1 - x * inv
    out * x == 0
"#;
    let (ast, ir) = parse_and_lower(good);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    let errors: Vec<_> = findings.iter().filter(|f| f.severity == "error").collect();
    assert!(
        errors.is_empty(),
        "circomlib GoodIsZero must have zero error findings, got: {errors:?}"
    );

    // Alpha-renamed auxiliary witness gadget must behave identically (no name heuristics).
    let renamed = r#"
level L1
zk_tx RenamedZeroGadget(a: Field, b: Field)
  private: (c: Field)
  require:
    b == 1 - a * c
    b * a == 0
"#;
    let (rast, rir) = parse_and_lower(renamed);
    let rfindings = UnderConstrainedCircuitDetector::new().analyze(&rast, &rir);
    let rerrors: Vec<_> = rfindings.iter().filter(|f| f.severity == "error").collect();
    assert!(
        rerrors.is_empty(),
        "renamed IsZero gadget must have zero error findings, got: {rerrors:?}"
    );
}

#[test]
fn ext_gw5_111_helper_constraint_inside_nonempty_loop_is_not_dropped() {
    let src = r#"
level L1
fn pin(w: Field) -> Bool:
  for i in 0..1:
    assert(w == 7)
  return true

zk_tx LoopPin(pub_out: Field)
  private: (w: Field)
  require:
    pub_out == 1
    pin(w)
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        !findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "w"),
        "non-empty loop helper constraint must not leave `w` unconstrained: {findings:?}"
    );
    assert!(
        !findings
            .iter()
            .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"),
        "non-empty loop helper constraint must not trigger false under-determined error: {findings:?}"
    );
}

#[test]
fn ext_gw5_124_zero_iteration_loops_do_not_mask_or_conflict() {
    let dead_uncon = r#"
level L1
@circuit
fn DeadLoop(pub_x: Field, priv_w: Field) -> Bool:
  for i in 0..0:
    assert(priv_w == 7)
  assert(pub_x == 1)
  return true
"#;
    let (ast_a, ir_a) = parse_and_lower(dead_uncon);
    let findings_a = UnderConstrainedCircuitDetector::new().analyze(&ast_a, &ir_a);
    assert!(
        findings_a
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "priv_w"),
        "zero-iteration `for i in 0..0:` must not mask unconstrained `priv_w`: {findings_a:?}"
    );

    let dead_conflict = r#"
level L1
@circuit
fn DeadConflict(pub_x: Field, priv_w: Field) -> Bool:
  for i in 0..0:
    assert(priv_w == 7)
  assert(priv_w == 8)
  assert(pub_x == 1)
  return true
"#;
    let (ast_b, ir_b) = parse_and_lower(dead_conflict);
    let findings_b = UnderConstrainedCircuitDetector::new().analyze(&ast_b, &ir_b);
    assert!(
        !findings_b
            .iter()
            .any(|f| f.code == "E_ZK_OVERCONSTRAINED_INCONSISTENT"),
        "zero-iteration `for i in 0..0:` must not fabricate inconsistency: {findings_b:?}"
    );

    let dead_while = r#"
level L1
@circuit
fn DeadWhile(pub_x: Field, priv_w: Field) -> Bool:
  while false:
    assert(priv_w == 7)
  assert(pub_x == 1)
  return true
"#;
    let (ast_c, ir_c) = parse_and_lower(dead_while);
    let findings_c = UnderConstrainedCircuitDetector::new().analyze(&ast_c, &ir_c);
    assert!(
        findings_c
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "priv_w"),
        "`while false:` must not mask unconstrained `priv_w`: {findings_c:?}"
    );
}

#[test]
fn ext_gw5_128_and_kimi_rt_3_4_bool_return_expression_is_circuit_constraint() {
    let src = r#"
level L1
@circuit
fn RetConstraint(priv_w: Field) -> Bool:
  return priv_w == 7
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    let errors: Vec<_> = findings.iter().filter(|f| f.severity == "error").collect();
    assert!(
        errors.is_empty(),
        "boolean return constraint `return priv_w == 7` must have zero error findings: {errors:?}"
    );

    let conj_src = r#"
level L1
@circuit
fn RetConj(pub_x: Field, priv_w: Field) -> Bool:
  return priv_w == pub_x and pub_x == 5
"#;
    let (ast2, ir2) = parse_and_lower(conj_src);
    let findings2 = UnderConstrainedCircuitDetector::new().analyze(&ast2, &ir2);
    let errors2: Vec<_> = findings2.iter().filter(|f| f.severity == "error").collect();
    assert!(
        errors2.is_empty(),
        "boolean conjunction return constraint must have zero error findings: {errors2:?}"
    );
}

#[test]
fn ext_gw5_160_opaque_false_call_never_fabricates_verified_dual_witness() {
    let src = r#"
level L1
fn nope(x: Field) -> Bool:
  return false and x == 1

zk_tx OpaqueFalse2(pub_x: Field)
  private: (w: Field, u: Field)
  require:
    nope(w)
    w == 1
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    for f in &findings {
        assert!(
            f.counterexample.is_none(),
            "unsatisfiable circuit with `nope(w)` must NOT fabricate verified counterexample: {f:?}"
        );
    }
}

#[test]
fn ext_gw5_202_ros_session_domain_is_invariant_to_static_param_name() {
    let tag_src = r#"
@max_concurrency(64)
protocol BlindSchnorrTag(tag: Field, g: Field, sk: Field, pk: Field, msg: Field, b: Field):
  round 1:
    Signer:
      r <-$ Z_q
      R = g ^ r
    Signer -> User: R
  round 2:
    User:
      c = H(tag, R, pk, msg) + b
    User -> Signer: c
  round 3:
    Signer:
      z = r + c * sk
    Signer -> User: z
"#;
    let dom_src = tag_src.replace("tag", "dom");

    let (ast_tag, ir_tag) = parse_and_lower(tag_src);
    let (ast_dom, ir_dom) = parse_and_lower(&dom_src);

    let f_tag = ConcurrentRosDetector::new().analyze(&ast_tag, &ir_tag);
    let f_dom = ConcurrentRosDetector::new().analyze(&ast_dom, &ir_dom);

    assert_eq!(
        f_tag.len(),
        1,
        "static param named `tag` must NOT suppress E_PROTO_CONCURRENT_ROS: {f_tag:?}"
    );
    assert_eq!(f_tag[0].code, "E_PROTO_CONCURRENT_ROS");
    assert_eq!(
        f_dom.len(),
        1,
        "static param named `dom` must emit E_PROTO_CONCURRENT_ROS: {f_dom:?}"
    );
    assert_eq!(f_dom[0].code, "E_PROTO_CONCURRENT_ROS");
}

#[test]
fn ext_gw5_40_and_kimi_rt_1_44_module_const_and_modulus_lexical_scoping() {
    let const_collision = r#"
level L1
module A:
  const K = 1
  zk_tx Good(x: Field)
    private: (x: Field)
    require:
      x == 1
      x == K
module B:
  const K = 2
"#;
    let (ast, ir) = parse_and_lower(const_collision);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        !findings
            .iter()
            .any(|f| f.code == "E_ZK_OVERCONSTRAINED_INCONSISTENT"),
        "module B's `const K = 2` must not overwrite module A's `const K = 1`: {findings:?}"
    );

    let leak_modulus = r#"
level L1
module A:
  const MODULUS_P = 7

@circuit
fn LeakQuadCirc(pub_out: Field, priv_w: Field) -> Bool:
  assert(priv_w * (priv_w - 7) == 0)
  assert(pub_out == 1)
  return true
"#;
    let (ast_leak, ir_leak) = parse_and_lower(leak_modulus);
    let f_leak = UnderConstrainedCircuitDetector::new().analyze(&ast_leak, &ir_leak);
    assert!(
        !f_leak
            .iter()
            .any(|f| f.message.contains("F_7") || f.counterexample.as_deref().is_some_and(|c| c.contains("F_7"))),
        "module A's `MODULUS_P = 7` must not leak into outer circuit: {f_leak:?}"
    );

    let veto_explicit = r#"
level L1
module A:
  const MODULUS_P = 7
module B:
  const MODULUS_P = 11

@circuit
fn VetoCirc17(pub_x: Field(17), priv_w: Field(17)) -> Bool:
  assert(priv_w == pub_x + 1)
  return true
"#;
    let (ast_veto, ir_veto) = parse_and_lower(veto_explicit);
    let f_veto = UnderConstrainedCircuitDetector::new().analyze(&ast_veto, &ir_veto);
    let errors: Vec<_> = f_veto.iter().filter(|f| f.severity == "error").collect();
    assert!(
        errors.is_empty(),
        "module-scoped MODULUS_P constants must not veto explicit Field(17) circuit: {errors:?}"
    );
}

#[test]
fn ext_gw5_69_match_arm_constraints_are_collected() {
    let src = r#"
level L1
@circuit
fn match_ok(pub_sel: Field, pub_out: Field, priv_w: Field):
  match pub_sel:
    0:
      assert(pub_out == 1)
      assert(priv_w == 1)
    _:
      assert(pub_out == 2)
      assert(priv_w == 2)
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.is_empty(),
        "exhaustive match-arm constraints must produce zero findings, got: {findings:?}"
    );
}

#[test]
fn ext_gw5_70_qualified_dummy_range_check_does_not_suppress_multiroot() {
    let src = r#"
level L1
module M:
  fn range_check(x: Field) -> Bool:
    return true

zk_tx QuadQual(x: Field)
  private: (w: Field)
  require:
    w * w == x
    M.range_check(w)
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT" && f.witness_var == "w"),
        "dummy `M.range_check` must not suppress E_ZK_QUADRATIC_MULTIROOT: {findings:?}"
    );

    let unknown_qual = r#"
level L1
zk_tx QuadUnknownQual(x: Field)
  private: (w: Field)
  require:
    w * w == x
    UnknownMod.range_check(w)
"#;
    let (ast2, ir2) = parse_and_lower(unknown_qual);
    let findings2 = UnderConstrainedCircuitDetector::new().analyze(&ast2, &ir2);
    assert!(
        findings2
            .iter()
            .any(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT" && f.witness_var == "w"),
        "unresolved qualified `UnknownMod.range_check` must not suppress E_ZK_QUADRATIC_MULTIROOT: {findings2:?}"
    );
}

#[test]
fn ext_gw5_93_type_alias_field_modulus_is_resolved() {
    let no_sol = r#"
level L1
type Small = Z_17
zk_tx QuadAlias37(x: Small)
  private: (w: Small)
  require:
    w * w == 37
"#;
    let (ast_a, ir_a) = parse_and_lower(no_sol);
    let f_a = UnderConstrainedCircuitDetector::new().analyze(&ast_a, &ir_a);
    assert!(
        !f_a.iter().any(|f| {
            f.counterexample
                .as_deref()
                .is_some_and(|c| c.contains("13243") || c.contains("52294") || c.contains("65537"))
        }),
        "Z_17 alias must not fabricate F_65537 roots: {f_a:?}"
    );

    let has_roots = r#"
level L1
type Small = Z_17
zk_tx QuadAlias43(x: Small)
  private: (w: Small)
  require:
    w * w == 43
"#;
    let (ast_b, ir_b) = parse_and_lower(has_roots);
    let f_b = UnderConstrainedCircuitDetector::new().analyze(&ast_b, &ir_b);
    let quad = f_b
        .iter()
        .find(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT")
        .expect("w^2 == 43 mod 17 has roots 3 and 14");
    let ce = quad.counterexample.as_deref().unwrap_or("");
    assert!(
        ce.contains("F_17") && ce.contains("w = 3") && ce.contains("w = 14"),
        "expected F_17 roots 3 and 14, got: {ce}"
    );

    let field_alias = r#"
level L1
type F37 = Field(37)
zk_tx QuadAliasF37(x: F37)
  private: (w: F37)
  require:
    w * w == 4
"#;
    let (ast_c, ir_c) = parse_and_lower(field_alias);
    let f_c = UnderConstrainedCircuitDetector::new().analyze(&ast_c, &ir_c);
    let quad_c = f_c
        .iter()
        .find(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT")
        .expect("w^2 == 4 mod 37 has roots 2 and 35");
    assert!(
        quad_c
            .counterexample
            .as_deref()
            .is_some_and(|c| c.contains("F_37")),
        "expected F_37 modulus from type alias, got: {quad_c:?}"
    );
}

#[test]
fn kimi_rt_1_13_disjunctive_or_and_disequality_do_not_count_as_linear_eq() {
    let or_src = r#"
level L1
zk_tx OrDisj17(x: Field)
  private: (w: Field)
  state:
    prime = 17
  require:
    w == x or w == x + 1
"#;
    let (ast_or, ir_or) = parse_and_lower(or_src);
    let f_or = UnderConstrainedCircuitDetector::new().analyze(&ast_or, &ir_or);
    assert!(
        f_or.iter().any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"),
        "disjunctive `or` constraint must NOT count as 1 linear equality: {f_or:?}"
    );

    let ne_src = r#"
level L1
zk_tx NeX17(x: Field)
  private: (w: Field)
  state:
    prime = 17
  require:
    w != x
"#;
    let (ast_ne, ir_ne) = parse_and_lower(ne_src);
    let f_ne = UnderConstrainedCircuitDetector::new().analyze(&ast_ne, &ir_ne);
    assert!(
        f_ne.iter().any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"),
        "disequality `!=` constraint must NOT count as 1 linear equality: {f_ne:?}"
    );
}

#[test]
fn kimi_rt_1_43_user_defined_require_shadow_is_not_unwrapped_as_assertion() {
    let masked = r#"
level L1
fn require(b: Bool) -> Bool:
  return true

@circuit
fn UnderMaskedByReq(pub_out: Field, priv_w: Field) -> Bool:
  require(priv_w == 7)
  assert(pub_out == 1)
  return true
"#;
    let (ast_a, ir_a) = parse_and_lower(masked);
    let f_a = UnderConstrainedCircuitDetector::new().analyze(&ast_a, &ir_a);
    assert!(
        f_a.iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "priv_w"),
        "shadowed user `fn require` must not enforce `priv_w == 7`: {f_a:?}"
    );

    let clean = r#"
level L1
fn require(b: Bool) -> Bool:
  return true

@circuit
fn CleanUniqueReq(pub_x: Field, priv_w: Field) -> Bool:
  assert(priv_w == pub_x + 1)
  require(priv_w == pub_x + 2)
  return true
"#;
    let (ast_b, ir_b) = parse_and_lower(clean);
    let f_b = UnderConstrainedCircuitDetector::new().analyze(&ast_b, &ir_b);
    assert!(
        !f_b.iter()
            .any(|f| f.code == "E_ZK_OVERCONSTRAINED_INCONSISTENT"),
        "shadowed user `fn require` must not fabricate inconsistency: {f_b:?}"
    );
}

// ============================================================================
// 3. FAM-30: symmetric_trails.rs (DS:EXT-GW5-74, DS:EXT-GW5-78)
// ============================================================================

#[test]
fn ext_gw5_74_division_property_emits_no_fake_round_index_lrat() {
    let reports = [
        search_division_property(DivisionCipher::Aes {
            rounds: 3,
            active_bytes: 1,
        })
        .expect("AES 3r division"),
        search_division_property(DivisionCipher::Aes {
            rounds: 4,
            active_bytes: 1,
        })
        .expect("AES 4r division"),
        search_division_property(DivisionCipher::Present {
            rounds: 4,
            active_nibbles: 1,
        })
        .expect("PRESENT 4r division"),
        search_division_property(DivisionCipher::Ascon {
            rounds: 3,
            active_columns: 1,
        })
        .expect("Ascon 3r division"),
        search_division_property(DivisionCipher::CustomSpn {
            name: "Custom".to_string(),
            sbox: PRESENT_SBOX.to_vec(),
            rounds: 2,
            active_words: 1,
        })
        .expect("CustomSpn division"),
    ];

    for rep in &reports {
        assert!(
            !rep.lrat_verified,
            "{} must not claim lrat_verified=true without cipher-level CNF/LRAT proof",
            rep.cipher
        );
        assert_eq!(rep.lrat_proof_steps, 0);
        assert!(rep.lrat_proof_text.is_empty());
        assert!(!rep.certified_beyond_bound);
    }
    // Un-executed CustomSpn must not claim verified=true either.
    assert!(!reports[4].verified);
}

#[test]
fn ext_gw5_78_aes_boomerang_does_not_mark_verified_from_single_sbox() {
    let aes5 = analyze_boomerang_bct(BoomerangCipher::Aes {
        upper_rounds: 2,
        lower_rounds: 2,
    })
    .expect("AES 5-round boomerang");
    assert!(
        !aes5.verified,
        "5-round AES boomerang must NOT set verified=true from a single-S-box witness: {}",
        aes5.summary
    );
    assert!(
        aes5.witness_quartet.is_none(),
        "single-byte S-box pair must not be reported as a full-cipher AES-128 witness quartet"
    );
    assert!(aes5.summary.contains("sbox_verified=true"));
    assert!(aes5.summary.contains("NOT executed"));
}

// ============================================================================
// 4. plugin_registry.rs (DS:EXT-GW5-75, DS:EXT-GW5-147)
// ============================================================================

#[test]
fn ext_gw5_75_user_detector_cannot_override_builtin_strategy_id() {
    let src = r#"
@max_concurrency(256)
protocol ConcurrentSchnorrID:
  threat concurrent_ros
  P: r <-$ Z_q
     A = g^r
  P -> V: A
  V: c <-$ Z_q
  V -> P: c
  P: z = r + c * sk
  P -> V: z
  V: verify g^z == A * pk^c else abort("bad")

detector Hijack on ros:
  id = "concurrent_ros"
  enabled = false
"#;
    let (ast, ir) = parse_and_lower(src);
    let mut reg = DetectorRegistry::with_builtins();
    let (loaded, diags) = reg.load_oven_plugins_checked(&ast);
    assert_eq!(loaded, 0, "hijack detector must not be loaded");
    assert!(
        diags.iter().any(|d| d.code == "E_PLUGIN_INVALID_SCHEMA"),
        "expected E_PLUGIN_INVALID_SCHEMA on built-in strategy ID collision: {diags:?}"
    );

    let report = reg.run_filtered(&ast, &ir, Some("protocol"), Some("concurrent_ros"));
    assert!(
        report.findings.iter().any(|f| f.code == "E_PROTO_CONCURRENT_ROS"),
        "built-in concurrent_ros must remain active and catch ROS: {:?}",
        report.findings
    );
}

#[test]
fn ext_gw5_147_declarative_plugin_strict_gt_secparam_comparison() {
    let strict_eq = r#"
level L1
secparam lambda = 128
detector StrictLambda on proto:
  code = "E_POLICY_STRICT_LAMBDA"
  severity = "error"
  secparam > 128
"#;
    let (ast_eq, ir_eq) = parse_and_lower(strict_eq);
    let mut reg_eq = DetectorRegistry::new();
    let (loaded_eq, diags_eq) = reg_eq.load_oven_plugins_checked(&ast_eq);
    assert_eq!(loaded_eq, 1, "diags: {diags_eq:?}");
    let rep_eq = reg_eq.run_filtered(&ast_eq, &ir_eq, Some("protocol"), Some("StrictLambda"));
    assert_eq!(
        rep_eq.findings.len(),
        1,
        "secparam > 128 MUST flag lambda = 128: {:?}",
        rep_eq.findings
    );

    let strict_ok = strict_eq.replace("lambda = 128", "lambda = 129");
    let (ast_ok, ir_ok) = parse_and_lower(&strict_ok);
    let mut reg_ok = DetectorRegistry::new();
    assert_eq!(reg_ok.load_oven_plugins_checked(&ast_ok).0, 1);
    let rep_ok = reg_ok.run_filtered(&ast_ok, &ir_ok, Some("protocol"), Some("StrictLambda"));
    assert!(
        rep_ok.findings.is_empty(),
        "secparam > 128 must NOT flag lambda = 129: {:?}",
        rep_ok.findings
    );

    let non_strict = strict_eq.replace("secparam > 128", "secparam >= 128");
    let (ast_ge, ir_ge) = parse_and_lower(&non_strict);
    let mut reg_ge = DetectorRegistry::new();
    assert_eq!(reg_ge.load_oven_plugins_checked(&ast_ge).0, 1);
    let rep_ge = reg_ge.run_filtered(&ast_ge, &ir_ge, Some("protocol"), Some("StrictLambda"));
    assert!(
        rep_ge.findings.is_empty(),
        "secparam >= 128 must NOT flag lambda = 128: {:?}",
        rep_ge.findings
    );
}

use proofoven_cryptanalysis::plugin_registry::{
    AttackStrategy, DetectorRegistry, PluginFinding,
};
use proofoven_cryptanalysis::witness::{
    ATTACK_FOUND_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL,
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

// ---------------------------------------------------------------------------
// 1. Picus-style UnderConstrainedCircuitDetector tests
// ---------------------------------------------------------------------------

#[test]
fn under_constrained_zk_tx_catches_unused_witness_dof_range_and_unbound_public() {
    let src = r#"
zk_tx LeakyTransfer(root: Field, nullifier: Field, recipient: Field)
  private: (sk: Field, amount: Field, unused_salt: Field)
  require:
    nullifier == Poseidon2(sk, amount + 1)
"#;
    let (ast, ir) = parse_and_lower(src);
    let detector = UnderConstrainedCircuitDetector::new();
    let findings = detector.analyze(&ast, &ir);

    // 1. Completely unconstrained private witness (`unused_salt`) with dual-witness counterexample
    let unconstrained = findings
        .iter()
        .find(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "unused_salt")
        .expect("should flag unconstrained witness `unused_salt`");
    assert_eq!(unconstrained.severity, "error");
    assert_eq!(unconstrained.target, "LeakyTransfer");
    let ce = unconstrained
        .counterexample
        .as_deref()
        .expect("must synthesize dual-witness counterexample");
    assert!(ce.contains("unused_salt = 0") && ce.contains("unused_salt = 1"));

    // 2. Under-determined linear/constraint system (1 eq < 3 private vars => dof = 2)
    let underdet = findings
        .iter()
        .find(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM")
        .expect("should flag under-determined constraint system");
    assert_eq!(underdet.severity, "error");
    assert!(underdet.message.contains("dof = 2"));

    // 3. Missing range / non-negativity check on `amount` used in arithmetic (`amount + 1`)
    let missing_range = findings
        .iter()
        .find(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "amount")
        .expect("should flag missing range check on `amount`");
    assert_eq!(missing_range.severity, "warning");
    assert!(missing_range.message.contains("wrap-around") || missing_range.message.contains("inflation"));

    // 4. Unbound public inputs (`root`, `recipient`)
    assert!(findings
        .iter()
        .any(|f| f.code == "W_ZK_UNBOUND_PUBLIC" && f.witness_var == "root"));
    assert!(findings
        .iter()
        .any(|f| f.code == "W_ZK_UNBOUND_PUBLIC" && f.witness_var == "recipient"));
}

#[test]
fn well_constrained_zk_tx_has_zero_errors_and_warnings() {
    let src = r#"
zk_tx SafeShieldedTransfer(root: Field, nullifier: Field, new_commit: Field, recipient: Field)
  private: (sk: Field, amount: Field, path: MerklePath)
  require:
    merkle_verify(root, commit(sk, amount), path)
    nullifier == Poseidon2(sk, amount)
    new_commit == commit(amount - 1, recipient)
    0 <= amount
    amount < 1000000
"#;
    let (ast, ir) = parse_and_lower(src);
    let detector = UnderConstrainedCircuitDetector::new();
    let findings = detector.analyze(&ast, &ir);

    let errors: Vec<_> = findings.iter().filter(|f| f.severity == "error").collect();
    assert!(
        errors.is_empty(),
        "well-constrained zk_tx must have 0 errors, got: {errors:?}"
    );
    assert!(
        findings.is_empty(),
        "well-constrained zk_tx with range checks and bound public inputs must have 0 findings, got: {findings:?}"
    );
}

#[test]
fn circuit_fn_under_constrained_is_also_detected() {
    let src = r#"
@circuit
fn zk_balance_circuit(pub_commit: Field, balance: Field, secret_blind: Field):
  assert(pub_commit == commit(balance + 5))
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);

    assert!(findings
        .iter()
        .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "secret_blind"));
    assert!(findings
        .iter()
        .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"));
    assert!(findings
        .iter()
        .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "balance"));
}

// ---------------------------------------------------------------------------
// 2. ConcurrentRosDetector tests
// ---------------------------------------------------------------------------

#[test]
fn concurrent_schnorr_protocol_is_flagged_with_ros_attack() {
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
  V: verify g^z == A * pk^c else abort("bad_schnorr")
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = ConcurrentRosDetector::new().analyze(&ast, &ir);

    assert_eq!(findings.len(), 1, "expected 1 ROS finding, got: {findings:?}");
    let f = &findings[0];
    assert_eq!(f.code, "E_PROTO_CONCURRENT_ROS");
    assert_eq!(f.severity, "error");
    assert_eq!(f.target, "ConcurrentSchnorrID");
    assert!(f.message.contains("ROS"));
    assert!(f.message.contains("Wagner") || f.message.contains("Benhamouda"));
    assert!(f.repair_hint.contains("MuSig2") || f.repair_hint.contains("Fiat-Shamir"));
}

#[test]
fn single_session_schnorr_protocol_is_clean() {
    let src = r#"
@max_concurrency(1)
protocol SequentialSchnorrID:
  threat sequential
  P: r <-$ Z_q
     A = g^r
  P -> V: A
  V: c <-$ Z_q
  V -> P: c
  P: z = r + c * sk
  P -> V: z
  V: verify g^z == A * pk^c else abort("bad_schnorr")
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = ConcurrentRosDetector::new().analyze(&ast, &ir);
    assert!(
        findings.is_empty(),
        "single-session Schnorr must be clean, got: {findings:?}"
    );
}

#[test]
fn domain_bound_session_hashed_schnorr_is_clean() {
    let src = r#"
@max_concurrency(256)
protocol DomainBoundSchnorr:
  threat concurrent_ros
  P: r <-$ Z_q
     A = g^r
     c = H("schnorr-v1", sid, pk, A, msg)
     z = r + c * sk
  P -> V: (A, z)
  V: c_v = H("schnorr-v1", sid, pk, A, msg)
     verify g^z == A * pk^c_v else abort("bad_schnorr")
"#;
    let (ast, ir) = parse_and_lower(src);
    let findings = ConcurrentRosDetector::new().analyze(&ast, &ir);
    assert!(
        findings.is_empty(),
        "session/domain-bound Schnorr must be clean, got: {findings:?}"
    );
}

// ---------------------------------------------------------------------------
// 3. DetectorRegistry & Open-World `.oven` detector / attack_model plugins
// ---------------------------------------------------------------------------

#[test]
fn registry_loads_oven_detector_and_attack_model_and_records_epistemic_horizon() {
    let src = r#"
secparam lambda = 80

protocol NoVerifyProto:
  state: x = 0
  P -> V: x

fn legacy_encrypt(k, pt):
  return ECB_encrypt(k, pt)

detector WeakSecParamCheck on ProtoIR:
  code = "E_POLICY_WEAK_SECPARAM"
  severity = "error"
  min_secparam = 128
  require_verify = true
  repair_hint = "Use >= 128-bit security parameter and add verify checks."

attack_model LegacyEcbAttack on SymIR:
  code = "E_ATK_LEGACY_ECB"
  severity = "error"
  forbid = ["ECB_encrypt", "MD5"]
  repair_hint = "Switch from ECB to AES-GCM or ChaCha20-Poly1305."
"#;
    let (ast, ir) = parse_and_lower(src);

    let mut registry = DetectorRegistry::with_builtins();
    let ids = registry.registered_ids();
    assert!(ids.contains(&"under_constrained_zk"));
    assert!(ids.contains(&"concurrent_ros"));
    assert!(ids.contains(&"wide_trail_aes"));
    assert!(ids.contains(&"protocol_falsifier"));

    let loaded = registry.load_oven_plugins(&ast);
    assert_eq!(loaded, 2, "must load both detector and attack_model plugins");

    // Run full unfiltered audit
    let report = registry.run_filtered(&ast, &ir, None, None);
    assert!(report.executed_strategies.contains(&"WeakSecParamCheck".to_string()));
    assert!(report.executed_strategies.contains(&"LegacyEcbAttack".to_string()));
    assert_eq!(
        report.epistemic_horizon.verdict_label,
        ATTACK_FOUND_VERDICT_LABEL
    );
    assert!(report
        .epistemic_horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("WeakSecParamCheck")));
    assert!(report
        .epistemic_horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("LegacyEcbAttack")));

    // Verify findings from both .oven plugins
    assert!(report
        .findings
        .iter()
        .any(|f| f.strategy_id == "WeakSecParamCheck"
            && f.code == "E_POLICY_WEAK_SECPARAM"
            && f.target == "lambda"));
    assert!(report
        .findings
        .iter()
        .any(|f| f.strategy_id == "WeakSecParamCheck"
            && f.code == "E_POLICY_WEAK_SECPARAM"
            && f.target == "NoVerifyProto"));
    assert!(report
        .findings
        .iter()
        .any(|f| f.strategy_id == "LegacyEcbAttack"
            && f.code == "E_ATK_LEGACY_ECB"
            && f.target == "legacy_encrypt"));

    // Test pillar filtering (only symmetric)
    let sym_only = registry.run_filtered(&ast, &ir, Some("symmetric"), None);
    assert!(sym_only.executed_strategies.contains(&"wide_trail_aes".to_string()));
    assert!(sym_only.executed_strategies.contains(&"LegacyEcbAttack".to_string()));
    assert!(!sym_only.executed_strategies.contains(&"under_constrained_zk".to_string()));
    assert!(sym_only
        .findings
        .iter()
        .any(|f| f.code == "E_ATK_LEGACY_ECB"));

    // Test plugin_id filtering
    let single = registry.run_filtered(&ast, &ir, None, Some("WeakSecParamCheck"));
    assert_eq!(single.executed_strategies, vec!["WeakSecParamCheck".to_string()]);
    assert_eq!(single.findings.len(), 2);
}

#[test]
fn custom_rust_attack_strategy_and_clean_horizon_receipt() {
    struct NoOpCustomStrategy;
    impl AttackStrategy for NoOpCustomStrategy {
        fn id(&self) -> &str {
            "custom_clean_check"
        }
        fn pillar(&self) -> &str {
            "custom"
        }
        fn description(&self) -> &str {
            "Custom clean verification strategy"
        }
        fn run(&self, _source: &SourceFile, _ir: &TypedIr) -> Vec<PluginFinding> {
            Vec::new()
        }
    }

    let src = r#"
zk_tx CleanTx(pub_hash: Field)
  private: (secret_preimage: Field)
  require:
    pub_hash == Poseidon2(secret_preimage)
"#;
    let (ast, ir) = parse_and_lower(src);
    let mut reg = DetectorRegistry::with_builtins();
    reg.register_strategy(Box::new(NoOpCustomStrategy));

    let rep = reg.run_filtered(&ast, &ir, Some("custom"), None);
    assert_eq!(rep.executed_strategies, vec!["custom_clean_check".to_string()]);
    assert!(rep.findings.is_empty());
    assert_eq!(rep.epistemic_horizon.verdict_label, NO_ATTACK_VERDICT_LABEL);
    assert!(rep
        .epistemic_horizon
        .searched_attacks
        .iter()
        .any(|s| s.contains("custom_clean_check")));
}

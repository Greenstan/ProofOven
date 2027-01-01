//! Regression tests for Spec 17 Gate `G-W5` Batch 5A:
//! - `FAM-21` (`DS:EXT-GW5-16` / `DS:EXT-GW5-17`): WASM CLI fail-closed parity
//! - `FAM-43` (`Kimi:RT-2-1`): Unbound V1 `Reduction` certificate refusal in `verify_cert`

use proofoven_certcheck::{
    check_certificate_json, CryptoBinOp, CryptoExpr, CryptoExprStep, ExprPath, HopEvidence,
    HopProof, NonNegRat, ProofCertificateV1, RatBound, ReductionEndpointTrace, ReductionEvidence,
    RewriteDir, RigorLevel,
};
use proofoven_wasm::{
    attack, bake_and_certify_rust, bake_l2, check, estimate, roast, verify_cert,
};

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn parse_json(raw: String) -> serde_json::Value {
    serde_json::from_str(&raw).expect("valid JSON response")
}

fn has_diag_code(resp: &serde_json::Value, code: &str) -> bool {
    resp["diagnostics"]
        .as_array()
        .is_some_and(|ds| ds.iter().any(|d| d["code"] == code))
}

fn sample_valid_endpoint_trace() -> ReductionEndpointTrace {
    let lhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("a".into())),
            Box::new(CryptoExpr::Var("b".into())),
        )),
    );
    let rhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("b".into())),
            Box::new(CryptoExpr::Var("a".into())),
        )),
    );
    ReductionEndpointTrace {
        lhs,
        rhs,
        steps: vec![CryptoExprStep {
            rule_id: "rw_add_comm".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::bin_r(ExprPath::Here),
        }],
    }
}

#[test]
fn broken_zk_circuit_fails_closed_in_bake_and_attack() {
    let broken_zk = r#"
level L2
zk_tx BrokenCircuit(y: Field)
  private: (x: Field, w: Field)
  require:
    y == x
"#;
    let l2 = parse_json(bake_l2(broken_zk, 128.0, false));
    assert_eq!(l2["ok"], false, "bake_l2 must fail on broken ZK circuit: {l2}");
    assert_eq!(l2["verdict"], "Burnt");
    assert!(l2["lean_code"].is_null());

    let rust = parse_json(bake_and_certify_rust(broken_zk, false));
    assert_eq!(
        rust["ok"], false,
        "bake_and_certify_rust must fail on broken ZK circuit: {rust}"
    );
    assert_eq!(rust["verdict"], "Burnt");
    assert_eq!(rust["certified_rust"], false);

    let atk = parse_json(attack(broken_zk));
    assert_eq!(atk["ok"], false, "attack must fail on broken ZK circuit: {atk}");
    assert_eq!(atk["verdict"], "Burnt");
}

#[test]
fn infoflow_secret_leak_fails_closed_in_bake_l2_and_certify_rust() {
    let leak_src = r#"
level L2

module S17A03_InfoflowDowngrade:
  protocol DirectSecretLeak
    threat active adversary (PPT)
  :
    parties: Sender, Receiver
    round 1:
      Sender:
        sk <-$ Bits(128)
      Sender -> Receiver: sk
"#;
    let l2 = parse_json(bake_l2(leak_src, 128.0, false));
    assert_eq!(
        l2["ok"], false,
        "bake_l2 must fail closed on E_INFOFLOW_SECRET_LEAK: {l2}"
    );
    assert!(
        has_diag_code(&l2, "E_INFOFLOW_SECRET_LEAK"),
        "expected E_INFOFLOW_SECRET_LEAK in bake_l2 diagnostics: {l2}"
    );
    assert!(l2["lean_code"].is_null());

    let rust = parse_json(bake_and_certify_rust(leak_src, false));
    assert_eq!(
        rust["ok"], false,
        "bake_and_certify_rust must fail closed on E_INFOFLOW_SECRET_LEAK: {rust}"
    );
    assert!(
        has_diag_code(&rust, "E_INFOFLOW_SECRET_LEAK"),
        "expected E_INFOFLOW_SECRET_LEAK in bake_and_certify_rust diagnostics: {rust}"
    );
    assert_eq!(rust["certified_rust"], false);
}

#[test]
fn r2_ux_02_unproved_protocol_fails_alone_and_with_decoy_lemma() {
    let alone_src = r#"
level L2
import std.assump.DDH

protocol OpaqueAssumed(G: PrimeOrderGroup(lambda))
  assuming DDH(G)
  threat malicious (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      y = H(x)
    Alice -> Bob: y
"#;
    let l2_alone = parse_json(bake_l2(alone_src, 128.0, false));
    assert_eq!(l2_alone["ok"], false, "unproved protocol must fail: {l2_alone}");
    assert!(
        has_diag_code(&l2_alone, "E_PROVER_EMPTY_PROOF"),
        "expected E_PROVER_EMPTY_PROOF: {l2_alone}"
    );
    assert!(l2_alone["lean_code"].is_null());

    let decoy_src = r#"
level L2
import std.assump.DDH

protocol OpaqueAssumed(G: PrimeOrderGroup(lambda))
  assuming DDH(G)
  threat malicious (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      y = H(x)
    Alice -> Bob: y

game DecoyA:
  k <-$ Bits(256)
  y = (x xor k) xor k
  return y

game DecoyB:
  k <-$ Bits(256)
  y = x
  return y

lemma unrelated_decoy
  claim: DecoyA ~= DecoyB
  bound: 0
proof:
  DecoyA ~> DecoyB by egg | loss: 0
"#;
    let l2_decoy = parse_json(bake_l2(decoy_src, 128.0, false));
    assert_eq!(
        l2_decoy["ok"], false,
        "unrelated decoy lemma must not bypass R2-UX-02: {l2_decoy}"
    );
    assert!(
        has_diag_code(&l2_decoy, "E_PROVER_EMPTY_PROOF"),
        "expected E_PROVER_EMPTY_PROOF with decoy lemma: {l2_decoy}"
    );
    assert!(l2_decoy["lean_code"].is_null());

    let rust_decoy = parse_json(bake_and_certify_rust(decoy_src, false));
    assert_eq!(
        rust_decoy["ok"], false,
        "bake_and_certify_rust must enforce per-target R2-UX-02: {rust_decoy}"
    );
    assert!(
        has_diag_code(&rust_decoy, "E_PROVER_EMPTY_PROOF"),
        "expected E_PROVER_EMPTY_PROOF in bake_and_certify_rust: {rust_decoy}"
    );
    assert_eq!(rust_decoy["certified_rust"], false);
}

#[test]
fn failing_inline_test_fails_closed_in_roast_and_bake_l2() {
    let failing_test_src = r#"
level L2
test "always_fails":
  assert(1 == 2)
"#;
    let r = parse_json(roast(failing_test_src, "", ""));
    assert_eq!(r["ok"], false, "roast must fail on failing inline test: {r}");
    assert!(r["error"].is_string());

    let l2 = parse_json(bake_l2(failing_test_src, 128.0, false));
    assert_eq!(l2["ok"], false, "bake_l2 must fail on failing inline test: {l2}");
    assert!(l2["lean_code"].is_null());
}

#[test]
fn stage1_error_fails_closed_in_roast_attack_and_check_unknown_notion() {
    let stage1_err = r#"
level L2
fn ttp(m1: Bits(128), m2: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  return (c1, c2)
"#;
    let r = parse_json(roast(stage1_err, "", ""));
    assert_eq!(r["ok"], false, "roast must fail closed on Stage-1 error: {r}");

    let atk = parse_json(attack(stage1_err));
    assert_eq!(atk["ok"], false, "attack must fail closed on Stage-1 Burnt error: {atk}");
    assert_eq!(atk["verdict"], "Burnt");

    let bad_notion = r#"
level L2
scheme Demo is SymEnc:
  fn enc(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m xor k

theorem bad_notion_claim
  claim: Demo is DefinitelyNotANotion
  bound: 0
proof:
  Demo ~> Demo by egg | loss: 0
"#;
    let chk = parse_json(check(bad_notion));
    assert_eq!(chk["ok"], false, "check must reject unknown claim notion: {chk}");
    assert!(
        has_diag_code(&chk, "E_PROVER_UNKNOWN_NOTION"),
        "expected E_PROVER_UNKNOWN_NOTION in check: {chk}"
    );
}

#[test]
fn ext_gw5_17_estimate_rejects_zero_loss_reduction_with_prover_diag() {
    let zero_loss_src = r#"
level L2
game Real:
  return 0
game Ideal:
  return 1
theorem reduce_zero_loss
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by reduce DDH(G) using Red_Zero | loss: 0
"#;
    let est = parse_json(estimate(zero_loss_src, 128.0, false));
    assert_eq!(
        est["ok"], false,
        "estimate must fail closed on zero-loss reduction: {est}"
    );
    assert!(
        has_diag_code(&est, "E_PROVER_REDUCE_INVALID_LOSS"),
        "expected E_PROVER_REDUCE_INVALID_LOSS in estimate diagnostics: {est}"
    );
}

#[test]
fn kimi_rt_2_1_verify_cert_rejects_unbound_v1_reduction() {
    let one = NonNegRat::from_u64_ratio(1, 1).unwrap();
    let ddh_bound = RatBound::of_term("Adv_DDH", one.clone());
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "ElGamal".into(),
        theorem_name: "elgamal_ind_cpa".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: vec!["DDH".into()],
        claimed_bound: ddh_bound.clone(),
        hops: vec![HopProof {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: ddh_bound.clone(),
            evidence: HopEvidence::Reduction(ReductionEvidence {
                assumption_name: "DDH".into(),
                adversary_name: "B_ddh".into(),
                advantage_factor: one,
                reduction_loss_term: ddh_bound,
                real_endpoint_trace: Some(sample_valid_endpoint_trace()),
                ideal_endpoint_trace: Some(sample_valid_endpoint_trace()),
            }),
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    let cert_json = serde_json::to_string(&cert).expect("serialize cert");

    let direct = serde_json::to_string(&check_certificate_json(&cert_json)).unwrap();
    let wasm_raw = verify_cert(&cert_json);
    assert_eq!(wasm_raw, direct, "verify_cert must stay byte-identical to certcheck");

    let wasm_val = parse_json(wasm_raw);
    assert_eq!(wasm_val["accepted"], false, "unbound V1 Reduction must be rejected: {wasm_val}");
    assert_eq!(wasm_val["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
}

#[test]
fn invalid_target_bits_rejected_in_bake_l2_and_estimate() {
    let clean_src = "level L2\nfn id(x: Bits(128)) -> Bits(128):\n  return x\n";
    for bad in [-1.0, -0.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let l2 = parse_json(bake_l2(clean_src, bad, false));
        assert_eq!(l2["ok"], false, "bake_l2 must reject target_bits={bad}: {l2}");
        assert_eq!(l2["verdict"], "Raw");
        assert!(l2["lean_code"].is_null());

        let est = parse_json(estimate(clean_src, bad, false));
        assert_eq!(est["ok"], false, "estimate must reject target_bits={bad}: {est}");
    }
}

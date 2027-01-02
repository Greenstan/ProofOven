#![forbid(unsafe_code)]

use proofoven_certcheck::{
    check_certificate_json, CryptoBinOp, CryptoExpr, CryptoExprStep, ExprPath, HopEvidence,
    HopProof, NonNegRat, ProofCertificateV1, RatBound, ReductionEndpointTrace, ReductionEvidence,
    RewriteDir, RigorLevel,
};
use proofoven_wasm::{
    attack, bake_l2, check, estimate, resolve, verify_cert,
};

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn parse_json(raw: String) -> serde_json::Value {
    serde_json::from_str(&raw).expect("valid JSON response")
}

#[test]
fn estimate_returns_verdict_and_fails_closed_on_burnt_and_syntax_errors() {
    let syntax_err = "level L2\nfn broken(\n";
    let e_syn = parse_json(estimate(syntax_err, 128.0, false));
    assert_eq!(e_syn["ok"], false);
    assert_eq!(e_syn["verdict"], "Raw");

    let burnt_zk = r#"
level L2
zk_tx BrokenCircuit(y: Field)
  private: (x: Field, w: Field)
  require:
    y == x
"#;
    let e_zk = parse_json(estimate(burnt_zk, 128.0, false));
    assert_eq!(e_zk["ok"], false, "estimate must fail closed on Burnt input: {e_zk}");
    assert_eq!(e_zk["verdict"], "Burnt");

    let l2_zk = parse_json(bake_l2(burnt_zk, 128.0, false));
    assert_eq!(l2_zk["ok"], false);
    assert_eq!(l2_zk["verdict"], "Burnt");
    assert!(l2_zk["lean_code"].is_null());

    let atk_zk = parse_json(attack(burnt_zk));
    assert_eq!(atk_zk["ok"], false);
    assert_eq!(atk_zk["verdict"], "Burnt");
}

#[test]
fn verify_cert_rejects_unbound_v1_reduction_identically_to_certcheck() {
    let one = NonNegRat::from_u64_ratio(1, 1).expect("1/1 valid");
    let ddh_bound = RatBound::of_term("Adv_DDH", one.clone());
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
    let trace = ReductionEndpointTrace {
        lhs,
        rhs,
        steps: vec![CryptoExprStep {
            rule_id: "rw_add_comm".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::bin_r(ExprPath::Here),
        }],
    };
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "Proto".into(),
        theorem_name: "thm".into(),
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
                adversary_name: "B".into(),
                advantage_factor: one,
                reduction_loss_term: ddh_bound,
                real_endpoint_trace: Some(trace.clone()),
                ideal_endpoint_trace: Some(trace),
            }),
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    let cert_json = serde_json::to_string(&cert).expect("serialize cert");

    let expected = serde_json::to_string(&check_certificate_json(&cert_json)).expect("json");
    let actual = verify_cert(&cert_json);
    assert_eq!(actual, expected);
    let val = parse_json(actual);
    assert_eq!(val["accepted"], false);
    assert_eq!(val["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
}

#[test]
fn resolve_reports_honest_labels_and_rejects_bad_check_notion() {
    let stub_src = r#"
level L1
stub ByteCipher : AEAD:
  properties: [IND_CCA]
  law rt(k, n, m, ad): dec(k, n, enc(k, n, m, ad), ad) == m
"#;
    let raw = resolve(stub_src, false, false);
    assert!(
        !raw.contains("L3-certified self-hosted .oven stdlib"),
        "WASM resolve must not overclaim L3-certified self-hosted stdlib: {raw}"
    );
    let parsed = parse_json(raw);
    assert!(parsed.is_object());

    let bad_notion = r#"
level L2
scheme Demo is SymEnc:
  fn enc(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m xor k

theorem bad_claim
  claim: Demo is NonExistentNotion
  bound: 0
proof:
  Demo ~> Demo by egg | loss: 0
"#;
    let chk = parse_json(check(bad_notion));
    assert_eq!(chk["ok"], false);
}

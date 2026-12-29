use proofoven_certcheck::*;
use proofoven_certcheck::cert::{ProofCertificateV1, AttachedLratProof};
use proofoven_certcheck::hop::*;
use proofoven_certcheck::rat::RatBound;
use std::collections::BTreeMap;

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    let base = std::env::args().nth(2).expect("usage: forge <mode> <real_v1.json> <out_dir>");
    let out_dir = std::env::args().nth(3).unwrap_or_else(|| ".".into());
    if mode == "v1" {
        let cert = ProofCertificateV1 {
            schema_version: 1,
            rigor_level: RigorLevel::L3,
            protocol_name: "P".into(),
            theorem_name: "forged".into(),
            typed_ir_blake3: "0".repeat(64),
            proof_pure_digest: String::new(),
            claim_start: "Real".into(),
            claim_end: "Ideal".into(),
            declared_assumptions: vec!["DDH(G)".into()],
            claimed_bound: RatBound::zero(),
            hops: vec![HopProof {
                from_game: "Real".into(),
                to_game: "Ideal".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::Reduction(ReductionEvidence {
                    assumption_name: "DDH(G)".into(),
                    adversary_name: "Red_in_name_only".into(),
                    advantage_factor: proofoven_certcheck::rat::NonNegRat::one(),
                    reduction_loss_term: RatBound::zero(),
                    real_endpoint_trace: None,
                    ideal_endpoint_trace: None,
                }),
            }],
            axioms: vec![],
            lrat_proofs: vec![],
        };
        let mut cert = cert;
        cert.seal_pure_digest();
        let s = serde_json::to_string_pretty(&cert).unwrap();
        std::fs::write(format!("{out_dir}/forged_v1.json"), &s).unwrap();
        println!("{:?}", check_certificate(&cert, &CheckLimits::default()));
    } else if mode == "v2" {
        // Two arbitrary distinct games, StatisticalV2 FailureUnionBound with 0 per_step and 0 loss.
        let g_from = GameIr {
            name: "Real".into(), params: vec![], private_state: vec!["a".into()],
            stmts: vec![
                GameStmt::Sample { var: "a".into(), domain: Domain::Bits { n: 1 } },
                GameStmt::Return { expr: CryptoExpr::Var("a".into()) },
            ],
        };
        let g_to = GameIr {
            name: "Ideal".into(), params: vec![], private_state: vec![],
            stmts: vec![
                GameStmt::Sample { var: "x".into(), domain: Domain::Bits { n: 128 } },
                GameStmt::Return { expr: CryptoExpr::Var("x".into()) },
            ],
        };
        let mut games = BTreeMap::new();
        games.insert("Real".into(), g_from);
        games.insert("Ideal".into(), g_to);
        let mut cert = ProofCertificateV2 {
            schema_version: 2,
            rigor_level: RigorLevel::L3,
            protocol_name: "P".into(),
            theorem_name: "forged_v2".into(),
            typed_ir_blake3: "0".repeat(64),
            proof_pure_digest: String::new(),
            claim_start: "Real".into(),
            claim_end: "Ideal".into(),
            games,
            declared_assumptions: vec![],
            claimed_bound: RatBound::zero(),
            hops: vec![HopProofV2 {
                from_game: "Real".into(),
                to_game: "Ideal".into(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::StatisticalV2 {
                    rule: StatRuleV2::FailureUnionBound { count: 1, per_step: proofoven_certcheck::rat::NonNegRat::zero() },
                    distance_bound: RatBound::zero(),
                },
            }],
            axioms: vec![],
            lrat_proofs: vec![],
        };
        cert.seal_pure_digest();
        let s = serde_json::to_string_pretty(&cert).unwrap();
        std::fs::write(format!("{out_dir}/forged_v2.json"), &s).unwrap();
        println!("{:?}", check_certificate_v2(&cert, &CheckLimits::default()));

    } else if mode == "v1_empty" {
        let raw = std::fs::read_to_string(&base).unwrap();
        let mut cert: ProofCertificateV1 = serde_json::from_str(&raw).unwrap();
        cert.claim_start = "FakeStart".into();
        cert.claim_end = "FakeStart".into();
        cert.hops = vec![];
        cert.seal_pure_digest();
        let s = serde_json::to_string_pretty(&cert).unwrap();
        std::fs::write(format!("{out_dir}/forged_v1_empty.json"), &s).unwrap();
        println!("{:?}", check_certificate(&cert, &CheckLimits::default()));
    } else if mode == "v1_trivial" {
        let raw = std::fs::read_to_string(&base).unwrap();
        let mut cert: ProofCertificateV1 = serde_json::from_str(&raw).unwrap();
        cert.claim_start = "FakeReal".into();
        cert.claim_end = "FakeIdeal".into();
        cert.hops = vec![HopProof {
            from_game: "FakeReal".into(),
            to_game: "FakeIdeal".into(),
            loss: RatBound::zero(),
            evidence: HopEvidence::CryptoExprEquiv {
                lhs: CryptoExpr::Var("x".into()),
                rhs: CryptoExpr::Var("x".into()),
                steps: vec![],
            },
        }];
        cert.seal_pure_digest();
        let s = serde_json::to_string_pretty(&cert).unwrap();
        std::fs::write(format!("{out_dir}/forged_v1_trivial.json"), &s).unwrap();
        println!("{:?}", check_certificate(&cert, &CheckLimits::default()));
    } else if mode == "v2_empty" {
        let raw = std::fs::read_to_string(&base).unwrap();
        let v: serde_json::Value = serde_json::from_str(&raw).unwrap();
        let ir_digest = v["typed_ir_blake3"].as_str().unwrap().to_string();
        let thm_name = v["theorem_name"].as_str().unwrap().to_string();
        let g = GameIr {
            name: "X".into(), params: vec![], private_state: vec![],
            stmts: vec![
                GameStmt::Sample { var: "x".into(), domain: Domain::Bits { n: 1 } },
                GameStmt::Return { expr: CryptoExpr::Var("x".into()) },
            ],
        };
        let mut games = BTreeMap::new();
        games.insert("X".into(), g);
        let mut cert = ProofCertificateV2 {
            schema_version: 2,
            rigor_level: RigorLevel::L3,
            protocol_name: "P".into(),
            theorem_name: thm_name,
            typed_ir_blake3: ir_digest,
            proof_pure_digest: String::new(),
            claim_start: "X".into(),
            claim_end: "X".into(),
            games,
            declared_assumptions: vec![],
            claimed_bound: RatBound::zero(),
            hops: vec![],
            axioms: vec![],
            lrat_proofs: vec![],
        };
        cert.seal_pure_digest();
        let s = serde_json::to_string_pretty(&cert).unwrap();
        std::fs::write(format!("{out_dir}/forged_v2_empty.json"), &s).unwrap();
        println!("{:?}", check_certificate_v2(&cert, &CheckLimits::default()));
    }
}

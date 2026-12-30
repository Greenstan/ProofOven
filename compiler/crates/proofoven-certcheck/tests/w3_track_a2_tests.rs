//! Focused regression tests for Wave W3 Track A2 (`AUD-QUANT-01`).

use num_bigint::BigUint;
use num_traits::One;
use proofoven_certcheck::*;
use std::collections::BTreeMap;

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn pow2_bound(num: u64, bits: u64) -> RatBound {
    RatBound::of_rat(NonNegRat::new(BigUint::from(num), BigUint::one() << (bits as usize)).unwrap())
}

fn v1_agm_cert(assumption_name: &str, declared: Vec<&str>) -> ProofCertificateV1 {
    let bound = pow2_bound(4, 256);
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "TestProto".into(),
        theorem_name: "test_thm".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: declared.into_iter().map(String::from).collect(),
        claimed_bound: bound.clone(),
        hops: vec![HopProof {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: bound.clone(),
            evidence: HopEvidence::Agm(AgmEvidence {
                group_name: "BLS12-381".into(),
                assumption_name: assumption_name.into(),
                poly_degree: 4,
                field_bits: 256,
                extract_bound: bound,
                quantum_threat: true,
            }),
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    cert
}

fn v2_agm_cert(assumption_name: &str, declared: Vec<&str>) -> ProofCertificateV2 {
    let bound = pow2_bound(4, 256);
    let g0 = GameIr {
        name: "G0".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![GameStmt::Return {
            expr: CryptoExpr::Var("elem_X".into()),
        }],
    };
    let g1 = GameIr {
        name: "G1".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![GameStmt::Return {
            expr: CryptoExpr::Var("elem_X".into()),
        }],
    };
    let mut games = BTreeMap::new();
    games.insert("G0".into(), g0);
    games.insert("G1".into(), g1);
    let mut cert = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "TestProtoV2".into(),
        theorem_name: "test_thm_v2".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        games,
        declared_assumptions: declared.into_iter().map(String::from).collect(),
        claimed_bound: bound.clone(),
        hops: vec![HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: bound.clone(),
            evidence: HopEvidenceV2::AgmV2 {
                group_name: "BLS12-381".into(),
                assumption_name: assumption_name.into(),
                poly_degree: 4,
                field_bits: 256,
                linear_rep_vars: vec!["elem_X".into()],
                extract_bound: bound,
                quantum_threat: true,
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    cert
}

#[test]
fn agm_quantum_threat_rejects_substring_and_non_disjunction_hybrids() {
    let lim = CheckLimits::default();
    let rejected = [
        "hybrid_rsa_mlwe",
        "DDH_hybrid_MLWE",
        "MLWE+Hybrid",
        "DDH + MLWE",
        "DDH(a | MLWE)",
        "MLWE | ",
        " | MLWE",
        "DDH || MLWE",
        "RSA | hybrid_mlwe",
        "MLWE",
        "DDH | CDH",
    ];
    for assump in rejected {
        let r1 = check_certificate(&v1_agm_cert(assump, vec![assump]), &lim);
        assert!(!r1.accepted);
        assert_eq!(
            r1.diagnostic_code.as_deref(),
            Some("E_CERT_AGM_QUANTUM_THREAT"),
            "V1 should reject `{assump}` with E_CERT_AGM_QUANTUM_THREAT"
        );

        let r2 = check_certificate_v2(&v2_agm_cert(assump, vec![assump]), &lim);
        assert!(!r2.accepted);
        assert_eq!(
            r2.diagnostic_code.as_deref(),
            Some("E_CERT_AGM_QUANTUM_THREAT"),
            "V2 should reject `{assump}` with E_CERT_AGM_QUANTUM_THREAT"
        );
    }
}

#[test]
fn agm_quantum_threat_accepts_top_level_pipe_disjunction_with_pq_family() {
    let lim = CheckLimits::default();
    let valid_hybrids = [
        "X25519 | MLWE",
        "DDH(P256) | std.assump.ML-KEM-768(k=3)",
        "RSA(3072) | Dilithium3",
        "ECDSA | SLH-DSA-128",
    ];
    for assump in valid_hybrids {
        let r1 = check_certificate(&v1_agm_cert(assump, vec![assump]), &lim);
        assert!(!r1.accepted, "V1 AGM still fails closed overall");
        assert_eq!(
            r1.diagnostic_code.as_deref(),
            Some("E_CERT_AGM_INVALID"),
            "V1 should pass quantum-threat check for `{assump}` and fail closed at E_CERT_AGM_INVALID"
        );

        let r2 = check_certificate_v2(&v2_agm_cert(assump, vec![assump]), &lim);
        assert!(!r2.accepted, "V2 AGM still fails closed overall");
        assert_eq!(
            r2.diagnostic_code.as_deref(),
            Some("E_CERT_AGM_INVALID"),
            "V2 should pass quantum-threat check for `{assump}` and fail closed at E_CERT_AGM_INVALID"
        );
    }

    // Accepted when the disjunction in declared_assumptions actually guards the assumption.
    let r1 = check_certificate(&v1_agm_cert("DDH", vec!["DDH", "DDH | MLWE"]), &lim);
    assert_eq!(r1.diagnostic_code.as_deref(), Some("E_CERT_AGM_INVALID"));
    let r2 = check_certificate_v2(&v2_agm_cert("DDH", vec!["DDH", "DDH | MLWE"]), &lim);
    assert_eq!(r2.diagnostic_code.as_deref(), Some("E_CERT_AGM_INVALID"));

    // M4: An unrelated PQ-hybrid disjunction in declared_assumptions must NOT guard `q-SDH`.
    let r1_bad = check_certificate(&v1_agm_cert("q-SDH", vec!["q-SDH", "DDH | MLWE"]), &lim);
    assert_eq!(
        r1_bad.diagnostic_code.as_deref(),
        Some("E_CERT_AGM_QUANTUM_THREAT")
    );
    let r2_bad = check_certificate_v2(&v2_agm_cert("q-SDH", vec!["q-SDH", "DDH | MLWE"]), &lim);
    assert_eq!(
        r2_bad.diagnostic_code.as_deref(),
        Some("E_CERT_AGM_QUANTUM_THREAT")
    );
}

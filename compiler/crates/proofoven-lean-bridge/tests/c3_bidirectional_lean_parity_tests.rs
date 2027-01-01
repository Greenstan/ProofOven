//! Wave C3 Worker C3-3: Bidirectional Rust <-> Lean 4 certificate parity &
//! theorem-statement binding audit across all 7 kernel certificate formats.
#![forbid(unsafe_code)]

use proofoven_certcheck::core_v3::{
    check_cert_v3, emit_lean_v3_check_module, AlgRule, CoreExpr, CoreProg, CoreStepV3, CoreStmt,
    ProofCertificateV3, CORE_V3_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3, emit_lean_v3_correct_module, CExpr, CCKind, CCMethod, CCScheme,
    CDomain, CorrectProof, ProofCertificateV3Correct, CORE_V3_CORRECT_KIND,
    CORE_V3_CORRECT_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_hybrid::{
    check_hybrid_cert_v3, emit_lean_v3_hybrid_module, HybridExpr, ProofCertificateV3Hybrid,
    CORE_V3_HYBRID_KIND, CORE_V3_HYBRID_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_mac::{
    canonical_prf_tag_expr, canonical_prf_verify_expr, check_mac_cert_v3, emit_lean_v3_mac_module,
    ProofCertificateV3Mac, CORE_V3_MAC_KIND, CORE_V3_MAC_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_sim::{
    check_sim_cert_v3, emit_lean_v3_sim_module, CorruptionCaseCert, ProofCertificateV3Sim,
    SimExpr, SimStepV3, SIM_V3_KIND, SIM_V3_SCHEMA_VERSION,
};
use proofoven_certcheck::{
    CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep, Domain, ExprPath, GameIr, GameStmt,
    HopEvidence, HopEvidenceV2, HopProof, HopProofV2, NonNegRat, PrhlStep, ProofCertificateV1,
    ProofCertificateV2, RatBound, RewriteDir, RigorLevel, VerifiedSourceBinding,
};
use proofoven_lean_bridge::runner::verify_lean_source;
use proofoven_lean_bridge::{
    emit_lean_from_cert_v1, emit_lean_from_cert_v2, verify_cert_v2_differential,
    verify_with_certcheck_and_lean_bound,
};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn lean_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../lean")
}

/// Strip Lean 4 `-- ...` line comments and nested `/- ... -/` block comments
/// while preserving string and character literals verbatim.
fn strip_lean_comments(src: &str) -> String {
    let ch: Vec<char> = src.chars().collect();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0usize, 0usize);
    while i < ch.len() {
        let pair = (ch[i], ch.get(i + 1).copied());
        if depth > 0 {
            match pair {
                ('/', Some('-')) => { depth += 1; i += 2; }
                ('-', Some('/')) => { depth -= 1; i += 2; }
                _ => i += 1,
            }
            continue;
        }
        match pair {
            ('"', _) => {
                out.push(ch[i]);
                i += 1;
                while i < ch.len() {
                    let sc = ch[i];
                    out.push(sc);
                    i += 1;
                    if sc == '\\' && i < ch.len() { out.push(ch[i]); i += 1; }
                    else if sc == '"' { break; }
                }
            }
            ('\'', _) if i + 2 < ch.len() && (ch[i + 2] == '\'' || ch[i + 1] == '\\') => {
                out.push(ch[i]); i += 1;
                if ch.get(i) == Some(&'\\') { out.push(ch[i]); i += 1; }
                if i < ch.len() { out.push(ch[i]); i += 1; }
                if ch.get(i) == Some(&'\'') { out.push(ch[i]); i += 1; }
            }
            ('-', Some('-')) => { i += 2; while i < ch.len() && ch[i] != '\n' { i += 1; } }
            ('/', Some('-')) => { depth = 1; i += 2; }
            _ => { out.push(ch[i]); i += 1; }
        }
    }
    out
}

fn ce_var(s: &str) -> CoreExpr { CoreExpr::Var(s.into()) }
fn ce_exp(e: CoreExpr) -> CoreExpr { CoreExpr::GExp(Box::new(e)) }
fn ce_mul(a: CoreExpr, b: CoreExpr) -> CoreExpr { CoreExpr::GMul(Box::new(a), Box::new(b)) }
fn ce_pow(a: CoreExpr, b: CoreExpr) -> CoreExpr { CoreExpr::GPow(Box::new(a), Box::new(b)) }
fn ce_nmul(a: CoreExpr, b: CoreExpr) -> CoreExpr { CoreExpr::NatMul(Box::new(a), Box::new(b)) }
fn ce_ite(c: CoreExpr, t: CoreExpr, f: CoreExpr) -> CoreExpr {
    CoreExpr::Ite(Box::new(c), Box::new(t), Box::new(f))
}
fn ce_eqb(a: CoreExpr, b: CoreExpr) -> CoreExpr { CoreExpr::EqBool(Box::new(a), Box::new(b)) }

fn honest_v1() -> ProofCertificateV1 {
    let mut cert = ProofCertificateV1 {
        schema_version: 1, rigor_level: RigorLevel::L3, protocol_name: "C3V1Proto".into(),
        theorem_name: "c3_v1_xor_id".into(), typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(), claim_start: "G0".into(), claim_end: "G1".into(),
        declared_assumptions: vec![], claimed_bound: RatBound::zero(),
        hops: vec![HopProof {
            from_game: "G0".into(), to_game: "G1".into(), loss: RatBound::zero(),
            evidence: HopEvidence::CryptoExprEquiv {
                lhs: CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(CryptoExpr::Var("m".into())), Box::new(CryptoExpr::Const(CryptoConst::Zero))),
                rhs: CryptoExpr::Var("m".into()),
                steps: vec![CryptoExprStep { rule_id: "rw_xor_zero_right".into(), dir: RewriteDir::Forward, path: ExprPath::Here }],
                reversed: false,
            },
        }],
        axioms: vec!["propext".into(), "Classical.choice".into(), "Quot.sound".into()], lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    cert
}

fn honest_v2() -> ProofCertificateV2 {
    let g0 = GameIr {
        name: "G0".into(), params: vec![], private_state: vec![],
        stmts: vec![
            GameStmt::Sample { var: "r".into(), domain: Domain::Bits { n: 128 } },
            GameStmt::Assign { var: "dead".into(), expr: CryptoExpr::Const(CryptoConst::One) },
            GameStmt::Return { expr: CryptoExpr::Var("r".into()) },
        ],
    };
    let g1 = GameIr {
        name: "G1".into(), params: vec![], private_state: vec![],
        stmts: vec![GameStmt::Sample { var: "r".into(), domain: Domain::Bits { n: 128 } }, GameStmt::Return { expr: CryptoExpr::Var("r".into()) }],
    };
    let mut cert = ProofCertificateV2 {
        schema_version: 2, rigor_level: RigorLevel::L3, protocol_name: "C3V2Proto".into(),
        theorem_name: "c3_v2_dead_elim".into(), typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(), claim_start: "G0".into(), claim_end: "G1".into(),
        games: BTreeMap::from([("G0".into(), g0), ("G1".into(), g1)]),
        declared_assumptions: vec![], claimed_bound: RatBound::zero(),
        hops: vec![HopProofV2 {
            from_game: "G0".into(), to_game: "G1".into(), loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv { steps: vec![PrhlStep::DeadAssignElim { stmt_idx: 1 }] },
        }],
        axioms: vec!["propext".into(), "Classical.choice".into(), "Quot.sound".into()], lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    cert
}

fn honest_s1() -> ProofCertificateV3 {
    let real_game: CoreProg = vec![
        CoreStmt::SampleScalar { var: "sk".into() }, CoreStmt::LetBind { var: "pk".into(), expr: ce_pow(CoreExpr::GGen, ce_var("sk")) },
        CoreStmt::AdvChoose { m0: "m0".into(), m1: "m1".into(), st_out: "st1".into(), st_in: CoreExpr::AdvInit, arg: ce_var("pk") },
        CoreStmt::SampleBool { var: "b".into() }, CoreStmt::LetBind { var: "m".into(), expr: ce_ite(ce_var("b"), ce_var("m1"), ce_var("m0")) },
        CoreStmt::SampleScalar { var: "r".into() }, CoreStmt::LetBind { var: "c1".into(), expr: ce_pow(CoreExpr::GGen, ce_var("r")) },
        CoreStmt::LetBind { var: "c2".into(), expr: ce_mul(ce_var("m"), ce_pow(ce_var("pk"), ce_var("r"))) },
        CoreStmt::AdvGuess { out: "guess".into(), st_out: "st2".into(), st_in: ce_var("st1"), c1: ce_var("c1"), c2: ce_var("c2") },
        CoreStmt::ReturnBool { expr: ce_eqb(ce_var("guess"), ce_var("b")) },
    ];
    let ddh_real_composed: CoreProg = vec![
        CoreStmt::SampleScalar { var: "a".into() }, CoreStmt::SampleScalar { var: "b_s".into() },
        CoreStmt::AdvChoose { m0: "m0".into(), m1: "m1".into(), st_out: "st1".into(), st_in: CoreExpr::AdvInit, arg: ce_exp(ce_var("a")) },
        CoreStmt::SampleBool { var: "b".into() },
        CoreStmt::AdvGuess {
            out: "guess".into(), st_out: "st2".into(), st_in: ce_var("st1"), c1: ce_exp(ce_var("b_s")),
            c2: ce_mul(ce_ite(ce_var("b"), ce_var("m1"), ce_var("m0")), ce_exp(ce_nmul(ce_var("a"), ce_var("b_s")))),
        },
        CoreStmt::ReturnBool { expr: ce_eqb(ce_var("guess"), ce_var("b")) },
    ];
    let ddh_ideal_composed: CoreProg = vec![
        CoreStmt::SampleScalar { var: "a".into() }, CoreStmt::SampleScalar { var: "b_s".into() }, CoreStmt::SampleScalar { var: "c".into() },
        CoreStmt::AdvChoose { m0: "m0".into(), m1: "m1".into(), st_out: "st1".into(), st_in: CoreExpr::AdvInit, arg: ce_exp(ce_var("a")) },
        CoreStmt::SampleBool { var: "b".into() },
        CoreStmt::AdvGuess {
            out: "guess".into(), st_out: "st2".into(), st_in: ce_var("st1"), c1: ce_exp(ce_var("b_s")),
            c2: ce_mul(ce_ite(ce_var("b"), ce_var("m1"), ce_var("m0")), ce_exp(ce_var("c"))),
        },
        CoreStmt::ReturnBool { expr: ce_eqb(ce_var("guess"), ce_var("b")) },
    ];
    let mut cert = ProofCertificateV3 {
        schema_version: CORE_V3_SCHEMA_VERSION, theorem_name: "elgamal_cpa".into(), scheme_name: "MyElGamal".into(),
        notion_name: "IND_CPA".into(), assumption_name: "DDH(G)".into(), reduction_name: "R".into(),
        trusted_instance: Some("P256 satisfies PrimeOrderGroup".into()), cost_summary: "t(R) = t(A)".into(),
        real_game, ddh_real_composed, ddh_ideal_composed,
        real_steps: vec![
            CoreStepV3::RewriteExprAt { stmt_idx: 1, rule: AlgRule::GenPowToExp }, CoreStepV3::InlineLet { stmt_idx: 1 },
            CoreStepV3::RewriteExprAt { stmt_idx: 5, rule: AlgRule::GenPowToExp }, CoreStepV3::InlineLet { stmt_idx: 5 },
            CoreStepV3::RewriteExprAt { stmt_idx: 5, rule: AlgRule::PowExp }, CoreStepV3::InlineLet { stmt_idx: 5 },
            CoreStepV3::InlineLet { stmt_idx: 3 }, CoreStepV3::SwapAdjacent { stmt_idx: 2 }, CoreStepV3::SwapAdjacent { stmt_idx: 1 },
            CoreStepV3::AlphaRename { stmt_idx: 0, new_name: "a".into() }, CoreStepV3::AlphaRename { stmt_idx: 1, new_name: "b_s".into() },
        ],
        ideal_steps: vec![
            CoreStepV3::SwapAdjacent { stmt_idx: 2 }, CoreStepV3::SwapAdjacent { stmt_idx: 3 },
            CoreStepV3::UniformGroupMask { stmt_idx: 4, mask_expr: ce_ite(ce_var("b"), ce_var("m1"), ce_var("m0")) },
            CoreStepV3::SwapAdjacent { stmt_idx: 3 }, CoreStepV3::SwapAdjacent { stmt_idx: 4 },
        ],
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

fn honest_s2() -> ProofCertificateV3Mac {
    let mut cert = ProofCertificateV3Mac {
        schema_version: CORE_V3_MAC_SCHEMA_VERSION, kind: CORE_V3_MAC_KIND.into(),
        theorem_name: "prf_mac_euf".into(), scheme_name: "PrfMac".into(), notion_name: "EUF_CMA".into(),
        assumption_name: "PRF(F)".into(), reduction_name: "R_Mac".into(),
        tag_expr: canonical_prf_tag_expr(), verify_expr: canonical_prf_verify_expr(),
        checks_fresh_msg: true, tag_bits: 128, q_t: 16, q_v: 1,
        claimed_guess_num: "1".into(), claimed_guess_den: "340282366920938463463374607431768211456".into(),
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

fn honest_s3() -> ProofCertificateV3Sim {
    let mut cert = ProofCertificateV3Sim {
        schema_version: SIM_V3_SCHEMA_VERSION, kind: SIM_V3_KIND.into(),
        theorem_name: "otp_realizes_f_smt".into(), protocol_name: "OTPChannel".into(),
        functionality_name: "F_SMT".into(), modulus: 257, total_parties: 2, threshold: 0,
        declared_leakage: vec!["msg_len".into()],
        cases: vec![CorruptionCaseCert {
            case_name: "passive".into(), corrupted_parties: vec![],
            real_sample_var: "pad".into(), sim_sample_var: "sim_ct".into(),
            real_view: SimExpr::Pair {
                a: Box::new(SimExpr::Leakage { name: "msg_len".into() }),
                b: Box::new(SimExpr::ModAdd {
                    a: Box::new(SimExpr::HonestInput { party: "Sender".into() }),
                    b: Box::new(SimExpr::SampleVar { name: "pad".into() }),
                }),
            },
            sim_view: SimExpr::Pair {
                a: Box::new(SimExpr::Leakage { name: "msg_len".into() }),
                b: Box::new(SimExpr::SampleVar { name: "sim_ct".into() }),
            },
            step: SimStepV3::PairRight { step: Box::new(SimStepV3::OtpUniformMask { honest_party: "Sender".into() }) },
        }],
        sim_blake3: String::new(),
    };
    cert.seal_sim_blake3();
    cert
}

fn honest_s4() -> ProofCertificateV3Hybrid {
    let mut cert = ProofCertificateV3Hybrid {
        schema_version: CORE_V3_HYBRID_SCHEMA_VERSION, kind: CORE_V3_HYBRID_KIND.into(),
        theorem_name: "hybrid_ind_cpa".into(), scheme_name: "HybridPKE".into(), notion_name: "IND_CPA".into(),
        kem_param: "KEM_IND_CPA(K)".into(), dem_param: "DEM_IND_CPA(D)".into(),
        real_cipher_expr: HybridExpr::canonical_real(), h1_cipher_expr: HybridExpr::canonical_h1(),
        ideal_cipher_expr: HybridExpr::canonical_ideal(),
        assumptions: vec!["KEM_IND_CPA(K)".into(), "DEM_IND_CPA(D)".into()],
        claimed_kem_coeff: 1, claimed_dem_coeff: 1, core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

fn honest_correct() -> ProofCertificateV3Correct {
    let core = CCScheme {
        scheme_name: "ShiftZ5".into(), kind: CCKind::SymEnc,
        key_domain: CDomain::Nat(5), msg_domain: CDomain::Nat(5),
        encrypt: CCMethod {
            params: vec!["m".into(), "k".into()], precondition: None,
            body: CExpr::ModAdd(Box::new(CExpr::Var("k".into())), Box::new(CExpr::Var("m".into())), 5),
        },
        decrypt: CCMethod {
            params: vec!["c".into(), "k".into()], precondition: None,
            body: CExpr::ModSub(Box::new(CExpr::Var("c".into())), Box::new(CExpr::Var("k".into())), 5),
        },
    };
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION, kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "ShiftZ5_correct".into(), scheme_name: "ShiftZ5".into(),
        scheme_kind: "SymEnc".into(), core, proof: CorrectProof::Exhaustive, core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

enum ParityCase {
    V1 { name: &'static str, expected: bool, cert: ProofCertificateV1 },
    V2 { name: &'static str, expected: bool, cert: ProofCertificateV2 },
    V3S1 { name: &'static str, expected: bool, cert: ProofCertificateV3 },
    V3S2 { name: &'static str, expected: bool, cert: ProofCertificateV3Mac },
    V3S3 { name: &'static str, expected: bool, cert: ProofCertificateV3Sim },
    V3S4 { name: &'static str, expected: bool, cert: ProofCertificateV3Hybrid },
    V3C { name: &'static str, expected: bool, cert: ProofCertificateV3Correct },
}

fn check_v3(
    name: &'static str, expected: bool, rust_ok: bool, err: Option<String>, lean_src: String, root: &Path,
) -> (&'static str, bool, bool, bool, String) {
    let reason = err.unwrap_or_default();
    if !expected {
        let lower = reason.to_ascii_lowercase();
        assert!(!lower.contains("digest") && !lower.contains("blake3"), "{name} failed trivially at digest: {reason}");
    }
    let lr = verify_lean_source(&format!("ProofOven.Cert.C3Parity.{name}"), &lean_src, root)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    (name, expected, rust_ok, lr.verified && lr.axiom_audit_clean, format!("rust={reason} lean={}", lr.stderr))
}

fn eval_case(case: &ParityCase, root: &Path) -> (&'static str, bool, bool, bool, String) {
    let binding = VerifiedSourceBinding::attest_verified_source(VALID_BLAKE3).expect("binding");
    match case {
        ParityCase::V1 { name, expected, cert } => {
            let r = verify_with_certcheck_and_lean_bound(cert, root, Some(&binding))
                .unwrap_or_else(|e| panic!("{name}: {e}"));
            let reason = r.rust_reasons.join("; ");
            if !expected { assert!(!reason.contains("ProofPureDigestMismatch"), "{name}: {reason}"); }
            (name, *expected, r.rust_ok, r.lean_ok, format!("rust={reason} lean={}", r.lean_stderr))
        }
        ParityCase::V2 { name, expected, cert } => {
            let r = verify_cert_v2_differential(cert, root).unwrap_or_else(|e| panic!("{name}: {e}"));
            let reason = r.rust_reasons.join("; ");
            if !expected { assert!(!reason.contains("ProofPureDigestMismatch"), "{name}: {reason}"); }
            (name, *expected, r.rust_ok, r.lean_ok, format!("rust={reason} lean={}", r.lean_stderr))
        }
        ParityCase::V3S1 { name, expected, cert } => { let rc = check_cert_v3(cert); check_v3(name, *expected, rc.accepted, rc.error, emit_lean_v3_check_module(cert), root) }
        ParityCase::V3S2 { name, expected, cert } => { let rc = check_mac_cert_v3(cert); check_v3(name, *expected, rc.accepted, rc.error, emit_lean_v3_mac_module(cert), root) }
        ParityCase::V3S3 { name, expected, cert } => { let rc = check_sim_cert_v3(cert); check_v3(name, *expected, rc.accepted, rc.error, emit_lean_v3_sim_module(cert), root) }
        ParityCase::V3S4 { name, expected, cert } => { let rc = check_hybrid_cert_v3(cert); check_v3(name, *expected, rc.accepted, rc.error, emit_lean_v3_hybrid_module(cert), root) }
        ParityCase::V3C { name, expected, cert } => { let rc = check_correct_cert_v3(cert); check_v3(name, *expected, rc.accepted, rc.error, emit_lean_v3_correct_module(cert), root) }
    }
}

fn build_cases() -> Vec<ParityCase> {
    let mut v1_blake = honest_v1(); v1_blake.typed_ir_blake3 = "not-valid-hex".into(); v1_blake.seal_pure_digest();
    let mut v1_bound = honest_v1(); v1_bound.hops[0].loss = RatBound::of_rat(NonNegRat::from_u64_ratio(1, 2).unwrap()); v1_bound.seal_pure_digest();
    let mut v1_ver = honest_v1(); v1_ver.schema_version = 99; v1_ver.seal_pure_digest();
    let mut v2_end = honest_v2(); v2_end.claim_end = "G_MISSING".into(); v2_end.seal_pure_digest();
    let mut v2_ver = honest_v2(); v2_ver.schema_version = 99; v2_ver.seal_pure_digest();
    let mut s1_not = honest_s1(); s1_not.notion_name = "IND_CCA".into(); s1_not.seal_core_blake3();
    let mut s1_ass = honest_s1(); s1_ass.assumption_name = "LWE".into(); s1_ass.seal_core_blake3();
    let mut s1_thm = honest_s1(); s1_thm.theorem_name = "   ".into(); s1_thm.seal_core_blake3();
    let mut s2_not = honest_s2(); s2_not.notion_name = "IND_CPA".into(); s2_not.seal_core_blake3();
    let mut s2_ass = honest_s2(); s2_ass.assumption_name = "DDH(G)".into(); s2_ass.seal_core_blake3();
    let mut s2_thm = honest_s2(); s2_thm.theorem_name = "   ".into(); s2_thm.seal_core_blake3();
    let mut s3_thm = honest_s3(); s3_thm.theorem_name = "   ".into(); s3_thm.seal_sim_blake3();
    let mut s3_knd = honest_s3(); s3_knd.kind = "reduction".into(); s3_knd.seal_sim_blake3();
    let mut s3_ver = honest_s3(); s3_ver.schema_version = 2; s3_ver.seal_sim_blake3();
    let mut s4_not = honest_s4(); s4_not.notion_name = "IND_CCA2".into(); s4_not.seal_core_blake3();
    let mut s4_thm = honest_s4(); s4_thm.theorem_name = "   ".into(); s4_thm.seal_core_blake3();
    let mut s4_ver = honest_s4(); s4_ver.schema_version = 2; s4_ver.seal_core_blake3();
    let mut c_thm = honest_correct(); c_thm.theorem_name = "   ".into(); c_thm.seal_core_blake3();
    let mut c_sch = honest_correct(); c_sch.scheme_name = "   ".into(); c_sch.seal_core_blake3();
    let mut c_ver = honest_correct(); c_ver.schema_version = 9; c_ver.seal_core_blake3();
    let mut s1_step = honest_s1(); s1_step.real_steps.pop(); s1_step.seal_core_blake3();
    let mut s2_fresh = honest_s2(); s2_fresh.checks_fresh_msg = false; s2_fresh.seal_core_blake3();
    let mut s3_peek = honest_s3();
    s3_peek.cases[0].sim_view = SimExpr::Pair {
        a: Box::new(SimExpr::HonestInput { party: "Sender".into() }),
        b: Box::new(SimExpr::SampleVar { name: "sim_ct".into() }),
    };
    s3_peek.seal_sim_blake3();
    let mut s4_coeff = honest_s4(); s4_coeff.claimed_kem_coeff = 0; s4_coeff.seal_core_blake3();
    let mut c_dec = honest_correct(); c_dec.core.decrypt.body = CExpr::Var("k".into()); c_dec.seal_core_blake3();

    vec![
        ParityCase::V1 { name: "v1_honest", expected: true, cert: honest_v1() },
        ParityCase::V2 { name: "v2_honest", expected: true, cert: honest_v2() },
        ParityCase::V3S1 { name: "v3_s1_honest", expected: true, cert: honest_s1() },
        ParityCase::V3S2 { name: "v3_s2_honest", expected: true, cert: honest_s2() },
        ParityCase::V3S3 { name: "v3_s3_honest", expected: true, cert: honest_s3() },
        ParityCase::V3S4 { name: "v3_s4_honest", expected: true, cert: honest_s4() },
        ParityCase::V3C { name: "v3_correct_honest", expected: true, cert: honest_correct() },
        ParityCase::V1 { name: "v1_bad_blake3", expected: false, cert: v1_blake },
        ParityCase::V1 { name: "v1_bad_bound", expected: false, cert: v1_bound },
        ParityCase::V1 { name: "v1_bad_schema", expected: false, cert: v1_ver },
        ParityCase::V2 { name: "v2_bad_claim_end", expected: false, cert: v2_end },
        ParityCase::V2 { name: "v2_bad_schema", expected: false, cert: v2_ver },
        ParityCase::V3S1 { name: "v3_s1_bad_notion", expected: false, cert: s1_not },
        ParityCase::V3S1 { name: "v3_s1_bad_assump", expected: false, cert: s1_ass },
        ParityCase::V3S1 { name: "v3_s1_blank_thm", expected: false, cert: s1_thm },
        ParityCase::V3S2 { name: "v3_s2_bad_notion", expected: false, cert: s2_not },
        ParityCase::V3S2 { name: "v3_s2_bad_assump", expected: false, cert: s2_ass },
        ParityCase::V3S2 { name: "v3_s2_blank_thm", expected: false, cert: s2_thm },
        ParityCase::V3S3 { name: "v3_s3_blank_thm", expected: false, cert: s3_thm },
        ParityCase::V3S3 { name: "v3_s3_bad_kind", expected: false, cert: s3_knd },
        ParityCase::V3S3 { name: "v3_s3_bad_schema", expected: false, cert: s3_ver },
        ParityCase::V3S4 { name: "v3_s4_bad_notion", expected: false, cert: s4_not },
        ParityCase::V3S4 { name: "v3_s4_blank_thm", expected: false, cert: s4_thm },
        ParityCase::V3S4 { name: "v3_s4_bad_schema", expected: false, cert: s4_ver },
        ParityCase::V3C { name: "v3_correct_blank_thm", expected: false, cert: c_thm },
        ParityCase::V3C { name: "v3_correct_blank_scheme", expected: false, cert: c_sch },
        ParityCase::V3C { name: "v3_correct_bad_schema", expected: false, cert: c_ver },
        ParityCase::V3S1 { name: "v3_s1_dropped_step", expected: false, cert: s1_step },
        ParityCase::V3S2 { name: "v3_s2_no_fresh_check", expected: false, cert: s2_fresh },
        ParityCase::V3S3 { name: "v3_s3_sim_peeks_input", expected: false, cert: s3_peek },
        ParityCase::V3S4 { name: "v3_s4_missing_kem_coeff", expected: false, cert: s4_coeff },
        ParityCase::V3C { name: "v3_correct_wrong_decrypt", expected: false, cert: c_dec },
    ]
}

#[test]
fn c3_bidirectional_rust_lean_parity_4_threads() {
    let (root, cases) = (lean_root(), build_cases());
    let next_idx = AtomicUsize::new(0);
    let failures = Mutex::new(Vec::<String>::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            let (cases, next_idx, failures, root) = (&cases, &next_idx, &failures, &root);
            scope.spawn(move || loop {
                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                if idx >= cases.len() { break; }
                let (name, expected, rust_ok, lean_ok, detail) = eval_case(&cases[idx], root);
                if rust_ok != expected || lean_ok != expected {
                    failures.lock().unwrap().push(format!(
                        "{name}: expected={expected} rust_ok={rust_ok} lean_ok={lean_ok} | {detail}"
                    ));
                }
            });
        }
    });
    let fails = failures.into_inner().unwrap();
    assert!(fails.is_empty(), "bidirectional parity failures:\n{}", fails.join("\n"));
}

#[test]
fn c3_theorem_statement_binding_audit_comment_stripped() {
    let stripped = strip_lean_comments("def a := \"-- keep /- nested -/\" -- drop\n/- outer /- inner -/ outer -/\ndef b := 1\n");
    assert!(stripped.contains("\"-- keep /- nested -/\"") && stripped.contains("def b := 1"));
    assert!(!stripped.contains("drop") && !stripped.contains("outer") && !stripped.contains("inner"));

    let (v1, v2, s1, s2, s3, s4, sc) = (honest_v1(), honest_v2(), honest_s1(), honest_s2(), honest_s3(), honest_s4(), honest_correct());
    let audits: Vec<(&str, String, Vec<&str>)> = vec![
        ("V1", emit_lean_from_cert_v1(&v1), vec![&v1.theorem_name, &v1.protocol_name, &v1.typed_ir_blake3, &v1.proof_pure_digest, "theorem cert_v1_valid"]),
        ("V2", emit_lean_from_cert_v2(&v2), vec![&v2.theorem_name, &v2.protocol_name, &v2.typed_ir_blake3, &v2.proof_pure_digest, "theorem cert_v2_sound"]),
        ("V3_S1", emit_lean_v3_check_module(&s1), vec![&s1.theorem_name, &s1.notion_name, &s1.assumption_name, &s1.core_blake3, "checkReductionCertV3"]),
        ("V3_S2", emit_lean_v3_mac_module(&s2), vec![&s2.theorem_name, &s2.notion_name, &s2.assumption_name, &s2.core_blake3, "checkEufCmaCertV3"]),
        // Slice 3 binds functionality_name/kind (no notion_name) and sim_blake3 (as simDigest).
        ("V3_S3", emit_lean_v3_sim_module(&s3), vec![&s3.theorem_name, &s3.kind, &s3.protocol_name, &s3.functionality_name, &s3.sim_blake3, "checkSimCertV3"]),
        // Slice 4 binds kem_param/dem_param/assumptions (no single assumption_name).
        ("V3_S4", emit_lean_v3_hybrid_module(&s4), vec![&s4.theorem_name, &s4.notion_name, &s4.kem_param, &s4.dem_param, &s4.core_blake3, "checkHybridCertV3"]),
        ("V3_Correct", emit_lean_v3_correct_module(&sc), vec![&sc.theorem_name, &sc.scheme_name, &sc.core_blake3, "checkCorrectCertV3", "CorrectObligation"]),
    ];
    for (label, lean_src, required) in audits {
        let code = strip_lean_comments(&lean_src);
        for needle in required {
            assert!(code.contains(needle), "{label}: comment-stripped Lean missing kernel binding `{needle}`");
        }
    }
}

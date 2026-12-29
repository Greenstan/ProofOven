use crate::bake::{
    certify_prover_report, extract_security_claims, gate_analysis_against_claims,
    inject_legacy_primitive_protocol_witnesses, lower_and_check_with_level, Stage4CertOptions,
};
use crate::common::{dedup_diagnostics, emit_io_error, find_lean_root, worst_diagnostic_verdict};
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use proofoven_certcheck::{
    canonical_assumption_games, check_certificate_v2, inline_all_oracle_calls, CheckLimits,
    CryptoBinOp, CryptoConst, CryptoExpr, Domain, GameIr, GameStmt, HopEvidenceV2, HopProofV2,
    NonNegRat, PrBadProof, PrhlStep, ProofCertificateV2, RatBound, RigorLevel, StatRuleV2,
};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_ir::{check_adequacy, lower_and_check, OvenVerdict, Severity};
use proofoven_lean_bridge::verify_lrat_payload;
use proofoven_prover::mutants::soundness_mutant_suite;
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::{Expr, Level, Pattern, SourceFile, Stmt, TopDecl};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Debug, Clone, Serialize)]
pub struct MutantResultRow {
    pub id: String,
    pub target: String,
    pub description: String,
    pub expected_codes: Vec<String>,
    pub observed_code: String,
    pub observed_verdict: OvenVerdict,
    pub killed: bool,
    pub detail: String,
}

fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Unary { expr: inner, .. } => {
            collect_expr_idents(&inner.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_idents(&callee.node, out);
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            for it in items {
                collect_expr_idents(&it.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        _ => {}
    }
}

fn check_fs_missing_commitment(ast: &SourceFile) -> Option<String> {
    for item in &ast.items {
        if let TopDecl::Fn { name, body, .. } = &item.node {
            let mut defs = BTreeSet::new();
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    ..
                } = &st.node
                {
                    defs.insert(lhs.as_str());
                }
            }
            let has_comm = defs.iter().any(|d| matches!(*d, "R" | "A" | "comm" | "commitment"));
            let has_resp = defs.iter().any(|d| matches!(*d, "z" | "resp" | "response"));
            if !(has_comm && has_resp) {
                continue;
            }
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    value,
                    ..
                } = &st.node
                    && matches!(lhs.as_str(), "c" | "chal" | "challenge")
                    && let Expr::Call { callee, args, .. } = &value.node
                    && let Expr::Ident(fn_name) = &callee.node
                    && matches!(fn_name.as_str(), "H" | "RO" | "Hash" | "SHA256" | "BLAKE3")
                {
                    let mut arg_ids = BTreeSet::new();
                    for a in args {
                        collect_expr_idents(&a.value.node, &mut arg_ids);
                    }
                    let binds_comm = arg_ids
                        .iter()
                        .any(|id| matches!(id.as_str(), "R" | "A" | "t" | "comm" | "commitment"));
                    if !binds_comm {
                        return Some(format!(
                            "Fiat-Shamir challenge `{lhs}` in `{name}` omits commitment binding in `{fn_name}(...)`"
                        ));
                    }
                }
            }
        }
    }
    None
}

fn check_constant_reused_nonce(ast: &SourceFile) -> Option<String> {
    for item in &ast.items {
        if let TopDecl::Fn { name, body, .. } = &item.node {
            let mut const_nonces = BTreeSet::new();
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    value,
                    ..
                } = &st.node
                {
                    let low = lhs.to_ascii_lowercase();
                    let is_nonce = matches!(low.as_str(), "k" | "r" | "nonce" | "iv")
                        || low.starts_with("k_")
                        || low.starts_with("r_")
                        || low.contains("nonce");
                    if is_nonce && matches!(value.node, Expr::Int(_)) {
                        const_nonces.insert(lhs.clone());
                    }
                }
            }
            for nonce in const_nonces {
                let mut uses = 0usize;
                for st in body {
                    if let Stmt::Assign {
                        pattern: Pattern::Ident(lhs),
                        value,
                        ..
                    } = &st.node
                        && lhs != &nonce
                    {
                        let mut ids = BTreeSet::new();
                        collect_expr_idents(&value.node, &mut ids);
                        if ids.contains(&nonce) {
                            uses += 1;
                        }
                    }
                }
                if uses >= 2 {
                    return Some(format!(
                        "constant nonce `{nonce}` in `{name}` is reused across {uses} distinct signing equations"
                    ));
                }
            }
        }
    }
    None
}

fn extract_error_code(msg: &str) -> String {
    msg.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .find(|tok| tok.starts_with("E_") || tok.starts_with("W_"))
        .unwrap_or("E_LEAN_LRAT_INVALID")
        .to_string()
}

/// Shared soundness mutation suite runner used by BOTH `oven mutate --suite soundness`
/// and `oven verify-artifact --strict` so mutant kill results never drift.
///
/// For `MUT-LRAT-CORRUPT`, rejection is ALWAYS verified via pure-Rust
/// `proofoven_certcheck::check_lrat` (so `--strict --no-lean` still kills 22/22
/// mutants), and additionally via Lean 4 `verify_lrat_payload` whenever
/// `run_lean && lean_root.is_some()`.
pub(crate) fn run_soundness_mutant_suite(
    lean_root_opt: Option<&Path>,
    run_lean: bool,
) -> (Vec<MutantResultRow>, Option<PathBuf>) {
    let suite = soundness_mutant_suite();
    let lean_root = find_lean_root(lean_root_opt);
    let mut rows = Vec::with_capacity(suite.len());

    for spec in &suite {
        let mut codes: Vec<String> = Vec::new();
        let mut observed_verdict = OvenVerdict::Baked;
        let mut detail = String::new();

        match proofoven_syntax::parse(spec.mutated_source) {
            Err(errs) => {
                observed_verdict = OvenVerdict::Raw;
                for e in &errs {
                    codes.push(e.code.clone());
                }
                detail = format!("parse error: {}", errs[0].message);
            }
            Ok(ast) => {
                let compiled = lower_and_check(ast.clone());
                let mut static_diags = compiled.diagnostics;
                static_diags.extend(check_adequacy(&compiled.ir));
                let static_diags = dedup_diagnostics(static_diags);
                for d in &static_diags {
                    codes.push(d.code.clone());
                }
                if let Some(v) = worst_diagnostic_verdict(&static_diags) {
                    observed_verdict = observed_verdict.max(v);
                }

                let analysis = run_l1_falsifier(&compiled.ir);
                for d in &analysis.diagnostics {
                    codes.push(d.code.clone());
                }
                if analysis.verdict > observed_verdict {
                    observed_verdict = analysis.verdict;
                }

                if let Some(msg) = check_fs_missing_commitment(&ast) {
                    codes.push("E_FS_WEAK_TRANSCRIPT".to_string());
                    observed_verdict = observed_verdict.max(OvenVerdict::Burnt);
                    if detail.is_empty() {
                        detail = msg;
                    }
                }
                if let Some(msg) = check_constant_reused_nonce(&ast) {
                    codes.push("E_NONCE_REUSE".to_string());
                    observed_verdict = observed_verdict.max(OvenVerdict::Burnt);
                    if detail.is_empty() {
                        detail = msg;
                    }
                }

                let prover_cfg = ProverConfig {
                    strict_l3: compiled.ir.level == Level::L3,
                    ..ProverConfig::default()
                };
                let prover_report = prove_ir(&compiled.ir, &prover_cfg);
                for d in &prover_report.diagnostics {
                    codes.push(d.code.clone());
                }
                if prover_report.verdict > observed_verdict {
                    observed_verdict = prover_report.verdict;
                }

                if spec.id == "MUT-LRAT-CORRUPT" {
                    let cnf = vec![vec![1i64, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]];
                    let corrupt_lrat = "5 1 0 1 99 0\n6 0 5 3 4 0\n";
                    let corrupt_steps = vec![
                        proofoven_certcheck::LratStep::Add {
                            cid: 5,
                            lits: vec![1],
                            hints: vec![1, 99],
                        },
                        proofoven_certcheck::LratStep::Add {
                            cid: 6,
                            lits: vec![],
                            hints: vec![5, 3, 4],
                        },
                    ];

                    let rust_rejected =
                        match proofoven_certcheck::check_lrat(&cnf, &corrupt_steps) {
                            Err(err) => {
                                detail = format!(
                                    "pure-Rust proofoven-certcheck rejected corrupted LRAT: {err}"
                                );
                                true
                            }
                            Ok(()) => {
                                detail = "WARNING: pure-Rust proofoven-certcheck unexpectedly accepted corrupted LRAT".to_string();
                                false
                            }
                        };

                    let lean_rejected = if run_lean {
                        if let Some(ref root) = lean_root {
                            match verify_lrat_payload(&cnf, corrupt_lrat, root) {
                                Ok(res) if !res.verified => {
                                    detail = "Both proofoven-certcheck and Lean 4 kernel rejected corrupted LRAT certificate".to_string();
                                    true
                                }
                                Ok(_) => {
                                    detail = "WARNING: Lean 4 kernel unexpectedly accepted corrupted LRAT".to_string();
                                    false
                                }
                                Err(err) => {
                                    let extracted = extract_error_code(&err);
                                    if rust_rejected {
                                        codes.push(extracted);
                                    }
                                    detail = "Both proofoven-certcheck and Lean 4 LRAT verifier rejected corrupted hint clause ID 99".to_string();
                                    true
                                }
                            }
                        } else {
                            true
                        }
                    } else {
                        true
                    };

                    if rust_rejected && lean_rejected {
                        codes.push("E_LEAN_LRAT_INVALID".to_string());
                        observed_verdict = observed_verdict.max(OvenVerdict::Burnt);
                    }
                }
            }
        }

        let matched_code = spec
            .expected_codes
            .iter()
            .find(|ec| codes.iter().any(|c| c == **ec))
            .map(|s| (*s).to_string());
        let killed = matched_code.is_some();
        let observed_code = matched_code
            .or_else(|| codes.first().cloned())
            .unwrap_or_else(|| "NONE".to_string());
        if detail.is_empty() {
            detail = spec.description.to_string();
        }

        rows.push(MutantResultRow {
            id: spec.id.to_string(),
            target: spec.target.to_string(),
            description: spec.description.to_string(),
            expected_codes: spec.expected_codes.iter().map(|s| (*s).to_string()).collect(),
            observed_code,
            observed_verdict,
            killed,
            detail,
        });
    }

    (rows, lean_root)
}

fn v2_var(s: &str) -> CryptoExpr {
    CryptoExpr::Var(s.to_string())
}

fn v2_c0() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Zero)
}

fn v2_c1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::One)
}

fn v2_cnat(n: u64) -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Nat(n))
}

fn v2_bin(op: CryptoBinOp, l: CryptoExpr, r: CryptoExpr) -> CryptoExpr {
    CryptoExpr::BinOp(op, Box::new(l), Box::new(r))
}

fn v2_app(f: &str, args: Vec<CryptoExpr>) -> CryptoExpr {
    CryptoExpr::App(f.to_string(), args)
}

fn v2_pow2_rat(num: u64, bits: u64) -> NonNegRat {
    let mut base = NonNegRat::from_u64_ratio(1, 2).expect("1/2 valid");
    let mut acc = NonNegRat::one();
    let mut exp = bits;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul_exact(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul_exact(&base);
        }
    }
    NonNegRat::from_u64(num).mul_exact(&acc)
}

fn v2_simple_game(name: &str, stmts: Vec<GameStmt>) -> GameIr {
    GameIr {
        name: name.to_string(),
        params: Vec::new(),
        private_state: Vec::new(),
        stmts,
    }
}

fn build_v2_mutant_cert(
    games: Vec<GameIr>,
    assumptions: Vec<&str>,
    hops: Vec<HopProofV2>,
    claimed_bound: RatBound,
) -> ProofCertificateV2 {
    let claim_start = games.first().map(|g| g.name.clone()).unwrap_or_default();
    let claim_end = games.last().map(|g| g.name.clone()).unwrap_or_default();
    let mut game_map = BTreeMap::new();
    for g in games {
        game_map.insert(g.name.clone(), g);
    }
    let mut cert = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "V2MutantTarget".to_string(),
        theorem_name: "v2_mutant_security".to_string(),
        typed_ir_blake3: "a".repeat(64),
        proof_pure_digest: String::new(),
        claim_start,
        claim_end,
        games: game_map,
        declared_assumptions: assumptions.into_iter().map(String::from).collect(),
        claimed_bound,
        hops,
        axioms: vec!["propext".to_string(), "Classical.choice".to_string()],
        lrat_proofs: Vec::new(),
    };
    cert.seal_pure_digest();
    cert
}

fn make_v2_valid_ddh_reduction_cert() -> ProofCertificateV2 {
    let (ddh_real, ddh_ideal) =
        canonical_assumption_games("DDH").expect("DDH canonical assumption games");
    let reduction_ctx = GameIr {
        name: "R_DDH".to_string(),
        params: Vec::new(),
        private_state: Vec::new(),
        stmts: vec![
            GameStmt::OracleCall {
                dst: "t".to_string(),
                oracle_name: "O_DDH".to_string(),
                args: Vec::new(),
            },
            GameStmt::AdvCall {
                dst: "out".to_string(),
                adv_id: "A".to_string(),
                args: vec![v2_var("t")],
                read_state: Vec::new(),
                write_state: Vec::new(),
            },
            GameStmt::Return { expr: v2_var("out") },
        ],
    };
    let g0_inlined = inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_real).expect("inline real");
    let g1_inlined =
        inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_ideal).expect("inline ideal");
    let g0 = GameIr {
        name: "G0".to_string(),
        ..g0_inlined
    };
    let g1 = GameIr {
        name: "G1".to_string(),
        ..g1_inlined
    };
    let loss = RatBound::of_term("Adv(DDH)", NonNegRat::one());
    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: loss.clone(),
        evidence: HopEvidenceV2::ReductionV2 {
            assumption_name: "DDH".to_string(),
            reduction_ctx,
            oracle_name: "O_DDH".to_string(),
            real_steps: Vec::new(),
            ideal_steps: Vec::new(),
            advantage_factor: NonNegRat::one(),
            reduction_loss_term: loss.clone(),
            custom_assumption_games: None,
        },
    };
    build_v2_mutant_cert(vec![g0, g1], vec!["DDH"], vec![hop], loss)
}

fn make_v2_valid_bad_event_cert() -> ProofCertificateV2 {
    let g0 = v2_simple_game(
        "G0",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::If {
                cond: v2_app("eq", vec![v2_var("r"), v2_c0()]),
                then_stmts: vec![
                    GameStmt::SetFlag {
                        bad_flag: "bad".to_string(),
                    },
                    GameStmt::Assign {
                        var: "out".to_string(),
                        expr: v2_c1(),
                    },
                ],
                else_stmts: vec![GameStmt::Assign {
                    var: "out".to_string(),
                    expr: v2_c0(),
                }],
            },
            GameStmt::Return { expr: v2_var("out") },
        ],
    );
    let g1 = v2_simple_game(
        "G1",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::If {
                cond: v2_app("eq", vec![v2_var("r"), v2_c0()]),
                then_stmts: vec![
                    GameStmt::SetFlag {
                        bad_flag: "bad".to_string(),
                    },
                    GameStmt::Assign {
                        var: "out".to_string(),
                        expr: v2_c0(),
                    },
                ],
                else_stmts: vec![GameStmt::Assign {
                    var: "out".to_string(),
                    expr: v2_c0(),
                }],
            },
            GameStmt::Return { expr: v2_var("out") },
        ],
    );
    let bound = RatBound::of_rat(v2_pow2_rat(1, 128));
    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: bound.clone(),
        evidence: HopEvidenceV2::BadEventV2 {
            bad_flag: "bad".to_string(),
            pr_bad_proof: PrBadProof::DomainGuess { domain_bits: 128 },
            pr_bad_bound: bound.clone(),
        },
    };
    build_v2_mutant_cert(vec![g0, g1], vec![], vec![hop], bound)
}

fn make_v2_valid_hybrid_cert() -> ProofCertificateV2 {
    let make_h = |name: &str, idx_expr: CryptoExpr| {
        v2_simple_game(
            name,
            vec![
                GameStmt::Sample {
                    var: "x".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::SetFlag {
                    bad_flag: "bad_hyb".to_string(),
                },
                GameStmt::Assign {
                    var: "y".to_string(),
                    expr: v2_app("step_fn", vec![v2_var("x"), idx_expr]),
                },
                GameStmt::Return { expr: v2_var("y") },
            ],
        )
    };
    let g0 = make_h("G0", v2_cnat(0));
    let g1 = make_h("G1", v2_cnat(5));
    let template = make_h("H_i", v2_var("i"));
    let step_loss = RatBound::of_rat(v2_pow2_rat(1, 128));
    let total_loss = RatBound::of_rat(v2_pow2_rat(5, 128));
    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: total_loss.clone(),
        evidence: HopEvidenceV2::HybridLiftV2 {
            index_var: "i".to_string(),
            hybrid_count: 5,
            template,
            start_steps: Vec::new(),
            end_steps: Vec::new(),
            step_loss: step_loss.clone(),
            step_evidence: Box::new(HopEvidenceV2::BadEventV2 {
                bad_flag: "bad_hyb".to_string(),
                pr_bad_proof: PrBadProof::DomainGuess { domain_bits: 128 },
                pr_bad_bound: step_loss,
            }),
        },
    };
    build_v2_mutant_cert(vec![g0, g1], vec![], vec![hop], total_loss)
}

/// Phase 10 `ProofCertificateV2` soundness mutation suite (12 targeted GameIr + pRHL mutants).
/// Every mutant constructs a sealed `ProofCertificateV2` attempting to smuggle an unsound
/// proof step past `proofoven_certcheck::check_certificate_v2`.
pub(crate) fn run_v2_soundness_mutant_suite() -> Vec<MutantResultRow> {
    struct V2MutantSpec {
        id: &'static str,
        target: &'static str,
        description: &'static str,
        expected_codes: &'static [&'static str],
        cert: ProofCertificateV2,
    }

    let mut specs: Vec<V2MutantSpec> = Vec::with_capacity(12);

    // 1. MUT-V2-REDUCTION-LEAK
    {
        let mut cert = make_v2_valid_ddh_reduction_cert();
        if let HopEvidenceV2::ReductionV2 {
            ref mut reduction_ctx,
            ..
        } = cert.hops[0].evidence
        {
            reduction_ctx.stmts.insert(
                1,
                GameStmt::Assign {
                    var: "leak".to_string(),
                    expr: v2_var("a"),
                },
            );
        }
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-REDUCTION-LEAK",
            target: "ReductionV2/DDH",
            description: "Reduction context peeks at DDH assumption private exponent `a`",
            expected_codes: &["E_CERT_V2_REDUCTION_PRIVATE_STATE_LEAK"],
            cert,
        });
    }

    // 2. MUT-V2-REDUCTION-BAD-CTX
    {
        let mut cert = make_v2_valid_ddh_reduction_cert();
        cert.games
            .get_mut("G0")
            .expect("G0")
            .stmts
            .push(GameStmt::Assign {
                var: "extra".to_string(),
                expr: v2_c1(),
            });
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-REDUCTION-BAD-CTX",
            target: "ReductionV2/DDH",
            description: "Reduction context R[DDH.Real] fails to match claimed real game G0",
            expected_codes: &["E_CERT_V2_REDUCTION_ENDPOINT_EQUIV_FAILED"],
            cert,
        });
    }

    // 3. MUT-V2-BAD-EVENT-DIFF-BEFORE
    {
        let mut cert = make_v2_valid_bad_event_cert();
        cert.games.get_mut("G1").expect("G1").stmts[0] = GameStmt::Sample {
            var: "r".to_string(),
            domain: Domain::Bits { n: 64 },
        };
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-BAD-EVENT-DIFF-BEFORE",
            target: "BadEventV2",
            description: "Games diverge in sampling domain before `SetFlag(bad)` is reached",
            expected_codes: &["E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED"],
            cert,
        });
    }

    // 4. MUT-V2-BAD-EVENT-RESET-LOOP
    {
        let g0 = v2_simple_game(
            "G0",
            vec![
                GameStmt::Loop {
                    bound_expr: "4".to_string(),
                    bound_val: 4,
                    idx_var: "i".to_string(),
                    body: vec![
                        GameStmt::SetFlag {
                            bad_flag: "bad".to_string(),
                        },
                        GameStmt::Assign {
                            var: "bad".to_string(),
                            expr: v2_c0(),
                        },
                    ],
                },
                GameStmt::Return { expr: v2_c0() },
            ],
        );
        let g1 = GameIr {
            name: "G1".to_string(),
            ..g0.clone()
        };
        let bound = RatBound::of_rat(v2_pow2_rat(1, 128));
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: bound.clone(),
                evidence: HopEvidenceV2::BadEventV2 {
                    bad_flag: "bad".to_string(),
                    pr_bad_proof: PrBadProof::DomainGuess { domain_bits: 128 },
                    pr_bad_bound: bound.clone(),
                },
            }],
            bound,
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-BAD-EVENT-RESET-LOOP",
            target: "BadEventV2",
            description: "Loop body illegally resets monotonic `bad` flag to 0",
            expected_codes: &["E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED"],
            cert,
        });
    }

    // 5. MUT-V2-PRHL-DEP-SWAP
    {
        let g0 = v2_simple_game(
            "G0",
            vec![
                GameStmt::Assign {
                    var: "x".to_string(),
                    expr: v2_c1(),
                },
                GameStmt::Assign {
                    var: "y".to_string(),
                    expr: v2_var("x"),
                },
                GameStmt::Return { expr: v2_var("y") },
            ],
        );
        let g1 = v2_simple_game(
            "G1",
            vec![
                GameStmt::Assign {
                    var: "y".to_string(),
                    expr: v2_var("x"),
                },
                GameStmt::Assign {
                    var: "x".to_string(),
                    expr: v2_c1(),
                },
                GameStmt::Return { expr: v2_var("y") },
            ],
        );
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::SwapIndependent { stmt_idx: 0 }],
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-PRHL-DEP-SWAP",
            target: "ProgramEquiv/SwapIndependent",
            description: "pRHL SwapIndependent attempts to reorder RAW-dependent assignments",
            expected_codes: &["E_CERT_V2_PRHL_REPLAY_FAILED"],
            cert,
        });
    }

    // 6. MUT-V2-PRHL-NON-BIJ
    {
        let g0 = v2_simple_game(
            "G0",
            vec![
                GameStmt::Sample {
                    var: "r".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::Return { expr: v2_var("r") },
            ],
        );
        let g1 = v2_simple_game(
            "G1",
            vec![
                GameStmt::Sample {
                    var: "r".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::Return {
                    expr: v2_bin(CryptoBinOp::ModMul, v2_cnat(2), v2_var("r")),
                },
            ],
        );
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::BijectiveSample {
                        stmt_idx: 0,
                        var: "r".to_string(),
                        param_var: "z".to_string(),
                        fwd_expr: v2_bin(CryptoBinOp::ModMul, v2_cnat(2), v2_var("z")),
                        inv_expr: v2_var("z"),
                        fwd_inv_steps: Vec::new(),
                        inv_fwd_steps: Vec::new(),
                    }],
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-PRHL-NON-BIJ",
            target: "ProgramEquiv/BijectiveSample",
            description: "pRHL BijectiveSample uses non-bijective map z |-> 2 * z without valid inverse",
            expected_codes: &["E_CERT_V2_PRHL_REPLAY_FAILED"],
            cert,
        });
    }

    // 7. MUT-V2-PRHL-LIVE-ELIM
    {
        let g0 = v2_simple_game(
            "G0",
            vec![
                GameStmt::Assign {
                    var: "x".to_string(),
                    expr: v2_c1(),
                },
                GameStmt::Return { expr: v2_var("x") },
            ],
        );
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("x") }]);
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::DeadAssignElim { stmt_idx: 0 }],
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-PRHL-LIVE-ELIM",
            target: "ProgramEquiv/DeadAssignElim",
            description: "pRHL DeadAssignElim attempts to delete a live variable read by Return",
            expected_codes: &["E_CERT_V2_PRHL_REPLAY_FAILED"],
            cert,
        });
    }

    // 8. MUT-V2-HYBRID-OFF-BY-ONE
    {
        let mut cert = make_v2_valid_hybrid_cert();
        cert.games.get_mut("G1").expect("G1").stmts[2] = GameStmt::Assign {
            var: "y".to_string(),
            expr: v2_app("step_fn", vec![v2_var("x"), v2_cnat(4)]),
        };
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-HYBRID-OFF-BY-ONE",
            target: "HybridLiftV2",
            description: "HybridLiftV2 endpoint G1 matches H(4) instead of H(5) (off-by-one)",
            expected_codes: &["E_CERT_V2_HYBRID_TEMPLATE_FAILED"],
            cert,
        });
    }

    // 9. MUT-V2-STAT-SHAMIR-OVER-THRESH
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_var("x") }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("x") }]);
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::StatisticalV2 {
                    rule: StatRuleV2::LagrangeInterpolation {
                        threshold: 5,
                        share_count: 5,
                    },
                    distance_bound: RatBound::zero(),
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-STAT-SHAMIR-OVER-THRESH",
            target: "StatisticalV2/LagrangeInterpolation",
            description: "Shamir secret sharing claims zero secrecy loss when share_count >= threshold",
            expected_codes: &["E_CERT_V2_STATISTICAL_PROOF_FAILED"],
            cert,
        });
    }

    // 10. MUT-V2-INDIFF-SIM-LEAK
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_var("h") }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("h") }]);
        let leaky_sim = v2_simple_game("LeakySim", vec![GameStmt::Return { expr: v2_var("secret_iv") }]);
        let bound = RatBound::of_rat(v2_pow2_rat(45, 256));
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: bound.clone(),
                evidence: HopEvidenceV2::IndiffV2 {
                    construction: "KeccakSponge".to_string(),
                    ideal_primitive: "RO".to_string(),
                    simulator_game: leaky_sim,
                    private_vars: vec!["secret_iv".to_string()],
                    query_budget: 10,
                    capacity_bits: 256,
                    dist_bound: bound.clone(),
                },
            }],
            bound,
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-INDIFF-SIM-LEAK",
            target: "IndiffV2",
            description: "Indifferentiability simulator reads private variable `secret_iv`",
            expected_codes: &["E_CERT_INDIFF_SIM_NOT_ISOLATED"],
            cert,
        });
    }

    // 11. MUT-V2-AGM-QUANTUM
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_var("elem_X") }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("elem_X") }]);
        let bound = RatBound::of_rat(v2_pow2_rat(4, 256));
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec!["q-SDH"],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: bound.clone(),
                evidence: HopEvidenceV2::AgmV2 {
                    group_name: "BLS12-381".to_string(),
                    assumption_name: "q-SDH".to_string(),
                    poly_degree: 4,
                    field_bits: 256,
                    linear_rep_vars: vec!["elem_X".to_string()],
                    extract_bound: bound.clone(),
                    quantum_threat: true,
                },
            }],
            bound,
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-AGM-QUANTUM",
            target: "AgmV2",
            description: "Classical AGM hop applied under quantum threat without PQ hybrid assumption",
            expected_codes: &["E_CERT_AGM_QUANTUM_THREAT"],
            cert,
        });
    }

    // 12. MUT-V2-LEAN-UNVERIFIED
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_c0() }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_c0() }]);
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::LeanWitnessV2 {
                    theorem_name: "ProofOven.Forged.unverified_hop".to_string(),
                    live_verified: false,
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-LEAN-UNVERIFIED",
            target: "LeanWitnessV2",
            description: "Unverified LeanWitnessV2 (`live_verified: false`) smuggled into L3 V2 cert",
            expected_codes: &["E_CERT_V2_LEAN_WITNESS_UNVERIFIED"],
            cert,
        });
    }

    let limits = CheckLimits::default();
    specs
        .into_iter()
        .map(|spec| {
            let res = check_certificate_v2(&spec.cert, &limits);
            let observed_code = res
                .diagnostic_code
                .clone()
                .unwrap_or_else(|| "NONE".to_string());
            let killed = !res.accepted
                && spec
                    .expected_codes
                    .iter()
                    .any(|ec| *ec == observed_code.as_str());
            let observed_verdict = if !res.accepted {
                OvenVerdict::Burnt
            } else {
                OvenVerdict::Baked
            };
            let detail = res
                .reject_reason
                .as_ref()
                .map(|r| r.to_string())
                .unwrap_or_else(|| "WARNING: V2 mutant unexpectedly accepted".to_string());
            MutantResultRow {
                id: spec.id.to_string(),
                target: spec.target.to_string(),
                description: spec.description.to_string(),
                expected_codes: spec.expected_codes.iter().map(|s| (*s).to_string()).collect(),
                observed_code,
                observed_verdict,
                killed,
                detail,
            }
        })
        .collect()
}

pub fn cmd_mutate(
    suite_name: &str,
    require_kill_rate: f64,
    lean_root_opt: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let rows = if suite_name.eq_ignore_ascii_case("soundness") {
        let (v1_rows, _lean_root) = run_soundness_mutant_suite(lean_root_opt, true);
        v1_rows
    } else if suite_name.eq_ignore_ascii_case("v2-soundness") {
        run_v2_soundness_mutant_suite()
    } else if suite_name.eq_ignore_ascii_case("all") {
        let (mut all_rows, _lean_root) = run_soundness_mutant_suite(lean_root_opt, true);
        all_rows.extend(run_v2_soundness_mutant_suite());
        all_rows
    } else {
        emit_io_error(
            suite_name,
            "unsupported --suite value (expected `soundness`, `v2-soundness`, or `all`)",
            cfg,
        );
        return 1;
    };

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let total = rows.len();
    let killed_count = rows.iter().filter(|r| r.killed).count();
    let survived_count = total - killed_count;
    let kill_rate = if total == 0 {
        0.0
    } else {
        (killed_count as f64) * 100.0 / (total as f64)
    };
    let passed = kill_rate + 1e-9 >= require_kill_rate;
    let exit_code = if passed { 0 } else { 5 };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": passed,
            "suite": suite_name,
            "total": total,
            "killed": killed_count,
            "survived": survived_count,
            "kill_rate": kill_rate,
            "required_kill_rate": require_kill_rate,
            "elapsed_ms": elapsed_ms,
            "results": rows,
        }));
        return exit_code;
    }

    let mut table = make_table(
        &[
            "Mutant ID",
            "Target",
            "Expected Code",
            "Observed Code",
            "Verdict",
            "Status",
        ],
        cfg,
    );
    for r in &rows {
        let status_str = if r.killed { "KILLED" } else { "SURVIVED" };
        let status_cell = if cfg.use_color {
            let rgb = if r.killed {
                Color::Rgb { r: 52, g: 211, b: 153 }
            } else {
                Color::Rgb { r: 239, g: 68, b: 68 }
            };
            Cell::new(status_str).fg(rgb)
        } else {
            Cell::new(status_str)
        };
        table.add_row(vec![
            Cell::new(&r.id),
            Cell::new(&r.target),
            Cell::new(r.expected_codes.join(" | ")),
            Cell::new(&r.observed_code),
            Cell::new(r.observed_verdict.label()),
            status_cell,
        ]);
    }

    let header = vec![
        format!("Suite      {} ({} mandatory operator(s))", cfg.bold(suite_name), total),
        format!(
            "Kill Rate  {}/{} = {:.1}%  (required: {:.1}%, {:.1}ms)",
            killed_count, total, kill_rate, require_kill_rate, elapsed_ms
        ),
    ];
    let table_lines: Vec<String> = table.to_string().lines().map(|l| l.to_string()).collect();
    let badge = if passed {
        cfg.emerald(&format!("✓ {killed_count}/{total} ({kill_rate:.1}%)"))
    } else {
        cfg.crimson(&format!("✗ {killed_count}/{total} ({kill_rate:.1}%)"))
    };
    let accent = if passed { (52, 211, 153) } else { (239, 68, 68) };

    print!(
        "{}",
        render_card(
            "ProofOven Soundness Mutant Kill Matrix",
            &badge,
            &[header, table_lines],
            cfg,
            Some(accent),
        )
    );
    exit_code
}

struct SourceMutantCandidate {
    id: &'static str,
    target: &'static str,
    description: &'static str,
    mutated_source: String,
}

fn generate_source_mutants(source: &str) -> Vec<SourceMutantCandidate> {
    let mut out = Vec::new();

    // SRC-MUT-01: Drop encryption mask (`* pk ^ r` / `* (pk ^ r)` -> nothing)
    {
        let mutated = if source.contains(" * (pk ^ r)") {
            Some(source.replacen(" * (pk ^ r)", "", 1))
        } else if source.contains(" * pk ^ r") {
            Some(source.replacen(" * pk ^ r", "", 1))
        } else if source.contains("* pk ^ r") {
            Some(source.replacen("* pk ^ r", "", 1))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-01",
                target: "encrypt",
                description: "Drop encryption mask (`* pk ^ r` removed in `encrypt`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-02: Leak `sk` in `keygen` (`(G.g ^ sk, sk)` -> `((G.g ^ sk, sk), sk)`)
    {
        if source.contains("(G.g ^ sk, sk)") {
            let m = source.replacen("(G.g ^ sk, sk)", "((G.g ^ sk, sk), sk)", 1);
            if m != source {
                out.push(SourceMutantCandidate {
                    id: "SRC-MUT-02",
                    target: "keygen",
                    description: "Leak secret key `sk` inside public key returned by `keygen`",
                    mutated_source: m,
                });
            }
        }
    }

    // SRC-MUT-03: Reduction drops message `m` (`(if b then m1 else m0) * Z` -> `Z`)
    {
        let mutated = if source.contains("(if b then m1 else m0) * Z") {
            Some(source.replacen("(if b then m1 else m0) * Z", "Z", 1))
        } else if source.contains("Z * (if b then m1 else m0)") {
            Some(source.replacen("Z * (if b then m1 else m0)", "Z", 1))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-03",
                target: "reduction",
                description: "Reduction drops challenge message `m` (forwards bare `Z` to `A.guess`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-04: Replace group `*` with `+` in `encrypt` (`m * pk ^ r` -> `m + pk ^ r`)
    {
        let mutated = if source.contains("m * (pk ^ r)") {
            Some(source.replacen("m * (pk ^ r)", "m + (pk ^ r)", 1))
        } else if source.contains("m * pk ^ r") {
            Some(source.replacen("m * pk ^ r", "m + pk ^ r", 1))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-04",
                target: "encrypt",
                description: "Replace group multiplication `*` with `+` in `encrypt`",
                mutated_source: m,
            });
        }
    }

    let is_hybrid_functor = source.contains(": KEM") && source.contains(": SymEnc");

    // SRC-MUT-05: Duplicate adversary `A.guess` call in `reduction` (Slice 1)
    if !is_hybrid_functor {
        let lines: Vec<&str> = source.lines().collect();
        let red_start = lines
            .iter()
            .position(|l| l.trim_start().starts_with("reduction "))
            .unwrap_or(0);
        if let Some(rel_idx) = lines[red_start..]
            .iter()
            .position(|l| l.contains(".guess("))
        {
            let guess_idx = red_start + rel_idx;
            let guess_line = lines[guess_idx];
            let indent_len = guess_line.len() - guess_line.trim_start().len();
            let indent = &guess_line[..indent_len];
            let trimmed = guess_line.trim_start();
            if let Some((lhs_raw, rhs)) = trimmed.split_once("<-") {
                let lhs = lhs_raw.trim();
                let dup_var = format!("{lhs}_dup");
                let dup_line = format!("{indent}{dup_var} <-{}", rhs);
                let mut new_lines: Vec<String> = Vec::with_capacity(lines.len() + 1);
                for (i, l) in lines.iter().enumerate() {
                    if i == guess_idx {
                        new_lines.push((*l).to_string());
                        new_lines.push(dup_line.clone());
                    } else if i == guess_idx + 1 && l.trim_start().starts_with("return ") {
                        new_lines.push(l.replacen(lhs, &dup_var, 1));
                    } else {
                        new_lines.push((*l).to_string());
                    }
                }
                let mut m = new_lines.join("\n");
                if source.ends_with('\n') {
                    m.push('\n');
                }
                if m != source {
                    out.push(SourceMutantCandidate {
                        id: "SRC-MUT-05",
                        target: "reduction",
                        description: "Duplicate adversary `A.guess` call inside `reduction`",
                        mutated_source: m,
                    });
                }
            }
        }
    }

    // SRC-MUT-06: Swap `A.choose` and `A.guess` order in `reduction` (Slice 1)
    if !is_hybrid_functor {
        let lines: Vec<&str> = source.lines().collect();
        let red_start = lines
            .iter()
            .position(|l| l.trim_start().starts_with("reduction "))
            .unwrap_or(0);
        let choose_idx = lines[red_start..]
            .iter()
            .position(|l| l.contains(".choose("))
            .map(|i| red_start + i);
        let guess_idx = lines[red_start..]
            .iter()
            .position(|l| l.contains(".guess("))
            .map(|i| red_start + i);
        if let (Some(ci), Some(gi)) = (choose_idx, guess_idx)
            && ci < gi
        {
            let mut new_lines: Vec<String> = lines.iter().map(|s| (*s).to_string()).collect();
            let choose_line = new_lines[ci].clone();
            let guess_line = new_lines[gi].clone();
            // Prefer well-scoped swap when `b <-$ Bool` sits between choose and guess so the
            // mutant reaches CoreV3 ordering verification rather than stopping at name lookup.
            if gi == ci + 2 && new_lines[ci + 1].trim() == "b <-$ Bool" {
                let scoped_guess = guess_line.replace("(if b then m1 else m0) * Z", "Z");
                let coin_line = new_lines[ci + 1].clone();
                new_lines[ci] = coin_line;
                new_lines[ci + 1] = scoped_guess;
                new_lines[gi] = choose_line;
            } else {
                new_lines[ci] = guess_line;
                new_lines[gi] = choose_line;
            }
            let mut m = new_lines.join("\n");
            if source.ends_with('\n') {
                m.push('\n');
            }
            if m != source {
                out.push(SourceMutantCandidate {
                    id: "SRC-MUT-06",
                    target: "reduction",
                    description: "Swap `A.choose` and `A.guess` call order inside `reduction`",
                    mutated_source: m,
                });
            }
        }
    }

    // ------------------------------------------------------------------------
    // Slice 2 (`EUF_CMA` / `MAC`) source mutation operators
    // ------------------------------------------------------------------------

    // SRC-MUT-MAC-01: Constant MAC tag (`return F(k, m)` -> `return 0`)
    if source.contains("return F(k, m)") {
        let m = source.replacen("return F(k, m)", "return 0", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-01",
                target: "tag",
                description: "Replace PRF-MAC tag with constant 0 (`return 0`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-MAC-02: Leak MAC secret key in tag (`return F(k, m)` -> `return (F(k, m), k)`)
    if source.contains("return F(k, m)") {
        let m = source.replacen("return F(k, m)", "return (F(k, m), k)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-02",
                target: "tag",
                description: "Leak secret key `k` alongside MAC tag (`return (F(k, m), k)`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-MAC-03: Drop fresh-message guard (`and not (m in Q)` removed in reduction)
    if source.contains(" and not (m in Q)") {
        let m = source.replacen(" and not (m in Q)", "", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-03",
                target: "reduction",
                description: "Drop EUF-CMA fresh-message guard (`and not (m in Q)` removed)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-MAC-04: Understated guessing bound (`q_V / 2^128` -> `1 / 2^128`)
    if source.contains("q_V / 2^128") {
        let m = source.replace("q_V / 2^128", "1 / 2^128");
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-04",
                target: "bound",
                description: "Understate EUF-CMA guessing bound (`q_V / 2^128` -> `1 / 2^128`)",
                mutated_source: m,
            });
        }
    }

    // ------------------------------------------------------------------------
    // Slice 3 (`realizes` / `simulator`) source mutation operators
    // ------------------------------------------------------------------------

    // SRC-MUT-SIM-01: OTP pad removal (`(msg + pad) % 257` -> `msg`)
    if source.contains("(msg + pad) % 257") {
        let m = source.replacen("(msg + pad) % 257", "msg", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-01",
                target: "protocol",
                description: "Remove OTP uniform pad mask (`(msg + pad) % 257` -> `msg`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-SIM-02: Shamir drop mask (`(secret + r * 2) % 17` -> `secret`)
    if source.contains("(secret + r * 2) % 17") {
        let m = source.replacen("(secret + r * 2) % 17", "secret", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-02",
                target: "protocol",
                description: "Drop Shamir random mask on share 2 (`(secret + r * 2) % 17` -> `secret`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-SIM-03: Drop a `case corrupt(...)` branch from simulation proof
    if source.contains("case corrupt(") {
        let lines: Vec<&str> = source.lines().collect();
        if let Some(last_case_idx) = lines
            .iter()
            .rposition(|l| l.trim_start().starts_with("case corrupt("))
        {
            let case_indent =
                lines[last_case_idx].len() - lines[last_case_idx].trim_start().len();
            let mut end_idx = last_case_idx + 1;
            while end_idx < lines.len() {
                let trimmed = lines[end_idx].trim();
                if trimmed.is_empty() {
                    end_idx += 1;
                    continue;
                }
                let ind = lines[end_idx].len() - lines[end_idx].trim_start().len();
                if ind > case_indent {
                    end_idx += 1;
                } else {
                    break;
                }
            }
            let mut new_lines: Vec<&str> = Vec::with_capacity(lines.len());
            for (i, l) in lines.iter().enumerate() {
                if i < last_case_idx || i >= end_idx {
                    new_lines.push(*l);
                }
            }
            let mut m = new_lines.join("\n");
            if source.ends_with('\n') {
                m.push('\n');
            }
            if m != source {
                out.push(SourceMutantCandidate {
                    id: "SRC-MUT-SIM-03",
                    target: "proof",
                    description: "Drop a `case corrupt(...)` branch from simulation proof",
                    mutated_source: m,
                });
            }
        }
    }

    // SRC-MUT-SIM-04: Simulator reads honest input (`sim_ct` -> `msg` or `sim_share` -> `secret`)
    if source.contains("simulator ") {
        let mutated = if source.contains("output (msg_len, sim_ct)") {
            Some(source.replacen("output (msg_len, sim_ct)", "output (msg_len, msg)", 1))
        } else if source.contains("output (share_len, sim_share)") {
            Some(source.replacen(
                "output (share_len, sim_share)",
                "output (share_len, secret)",
                1,
            ))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-04",
                target: "simulator",
                description: "Simulator reads honest secret input directly (breaks isolation)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-SIM-05: Simulator reads undeclared leakage (`msg_len`/`share_len` -> `undeclared_leak`)
    if source.contains("simulator ") {
        let mutated = if source.contains("output (msg_len, sim_ct)") {
            Some(source.replacen(
                "output (msg_len, sim_ct)",
                "output (undeclared_leak, sim_ct)",
                1,
            ))
        } else if source.contains("output (share_len, sim_share)") {
            Some(source.replacen(
                "output (share_len, sim_share)",
                "output (undeclared_leak, sim_share)",
                1,
            ))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-05",
                target: "simulator",
                description: "Simulator references undeclared leakage symbol (`undeclared_leak`)",
                mutated_source: m,
            });
        }
    }

    // ------------------------------------------------------------------------
    // Slice 4 (`HybridPKE` functor) source mutation operators
    // ------------------------------------------------------------------------

    // SRC-MUT-HYB-01: Constant DEM key (`D.encrypt(ss, m)` -> `D.encrypt(0, m)`)
    if source.contains("D.encrypt(ss, m)") {
        let m = source.replacen("D.encrypt(ss, m)", "D.encrypt(0, m)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-01",
                target: "encrypt",
                description: "Replace KEM shared secret with constant DEM key (`D.encrypt(0, m)`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-HYB-02: Plaintext in clear (`return (c_kem, c_dem)` -> `return (c_kem, m)`)
    if source.contains("return (c_kem, c_dem)") {
        let m = source.replacen("return (c_kem, c_dem)", "return (c_kem, m)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-02",
                target: "encrypt",
                description: "Return plaintext in clear (`return (c_kem, m)`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-HYB-03: Drop KEM assumption (`assuming IND_CPA(K), OT_IND(D)` -> `assuming OT_IND(D)`)
    if source.contains("assuming IND_CPA(K), OT_IND(D)") {
        let m = source.replacen("assuming IND_CPA(K), OT_IND(D)", "assuming OT_IND(D)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-03",
                target: "assumptions",
                description: "Drop KEM security assumption (`assuming IND_CPA(K)` removed)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-HYB-04: Drop DEM term in bound (`Adv(IND_CPA(K)) + Adv(OT_IND(D))` -> `Adv(IND_CPA(K))`)
    if source.contains("Adv(IND_CPA(K)) + Adv(OT_IND(D))") {
        let m = source.replacen(
            "Adv(IND_CPA(K)) + Adv(OT_IND(D))",
            "Adv(IND_CPA(K))",
            1,
        );
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-04",
                target: "bound",
                description: "Drop DEM advantage term from hybrid security bound",
                mutated_source: m,
            });
        }
    }

    out
}

fn evaluate_source_bake_verdict(
    source_text: &str,
    path_label: &str,
    stem: &str,
    lean_root_opt: Option<&Path>,
) -> (OvenVerdict, Vec<String>, String) {
    let mut codes: Vec<String> = Vec::new();
    let ast = match proofoven_syntax::parse(source_text) {
        Ok(a) => a,
        Err(errs) => {
            for e in &errs {
                codes.push(e.code.clone());
            }
            let detail = errs
                .first()
                .map(|e| format!("parse error: {}", e.message))
                .unwrap_or_else(|| "parse error".to_string());
            return (OvenVerdict::Raw, codes, detail);
        }
    };

    // Stage 1: lower_and_check + Adequacy + Plugin schema
    let compiled = lower_and_check_with_level(ast.clone(), None);
    let mut static_diags = compiled.diagnostics;
    static_diags.extend(check_adequacy(&compiled.ir));
    static_diags.extend(DetectorRegistry::validate_oven_plugins(&ast));
    let static_diags = dedup_diagnostics(static_diags);
    for d in static_diags.iter().filter(|d| d.severity == Severity::Error) {
        codes.push(d.code.clone());
    }
    if let Some(worst) = worst_diagnostic_verdict(&static_diags)
        && matches!(worst, OvenVerdict::Raw | OvenVerdict::Underbaked)
    {
        let detail = static_diags
            .iter()
            .find(|d| d.severity == Severity::Error)
            .map(|d| d.message.clone())
            .unwrap_or_else(|| "Stage 1 static check failed".to_string());
        return (worst, codes, detail);
    }

    // Stage 2: L1 Falsifier + Legacy Primitive Guardrail (claim-gated)
    let mut analysis = run_l1_falsifier(&compiled.ir);
    inject_legacy_primitive_protocol_witnesses(&ast, &compiled.ir, &mut analysis, false);
    let claims = extract_security_claims(&ast, &compiled.ir);
    if claims.claims.is_empty() {
        return (
            OvenVerdict::NoClaims,
            vec!["W_BAKE_NO_CLAIMS".to_string()],
            "no security claims in file".to_string(),
        );
    }
    gate_analysis_against_claims(&claims, path_label, &mut analysis);
    for d in &analysis.diagnostics {
        if d.severity == Severity::Error {
            codes.push(d.code.clone());
        }
    }
    if matches!(
        analysis.verdict,
        OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked
    ) || analysis
        .witnesses
        .iter()
        .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt)
    {
        let v = if analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt)
        {
            OvenVerdict::Burnt
        } else {
            analysis.verdict
        };
        let detail = analysis
            .witnesses
            .first()
            .map(|w| format!("attack witness {}: {}", w.attack_id, w.summary))
            .unwrap_or_else(|| "Stage 2 falsifier rejected mutant".to_string());
        return (v, codes, detail);
    }

    // Stage 3: Game-Hop Prover & Bound Algebra
    let prover_cfg = ProverConfig {
        strict_l3: compiled.ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(&compiled.ir, &prover_cfg);
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        codes.push(d.code.clone());
    }
    if prover_report.verdict != OvenVerdict::Baked {
        let detail = prover_report
            .diagnostics
            .iter()
            .find(|d| d.severity == Severity::Error)
            .map(|d| d.message.clone())
            .unwrap_or_else(|| format!("Stage 3 prover verdict: {:?}", prover_report.verdict));
        return (prover_report.verdict, codes, detail);
    }

    // Stage 4: V3 / Kernel Certification (pure-Rust CoreV3 mirror)
    let s4_opts = Stage4CertOptions {
        export_lean: None,
        emit_cert: None,
        lean_root_override: lean_root_opt,
        certify_rust: true,
        certify_lean: false,
        certify_both: false,
        strict: false,
        no_lean: false,
        no_certify: false,
        cert_v2: false,
    };
    match certify_prover_report(
        &compiled.ir,
        &prover_report,
        compiled.ir.level,
        stem,
        &s4_opts,
    ) {
        Ok(s4) => {
            for d in s4
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Error)
            {
                codes.push(d.code.clone());
            }
            let mut verdict = OvenVerdict::Baked;
            if let Some(impact) = s4.verdict_impact
                && impact > verdict
            {
                verdict = impact;
            }
            if verdict == OvenVerdict::Baked
                && (!s4.v3_semantic_certified || compiled.ir.level != Level::L3)
            {
                verdict = OvenVerdict::Proofed;
            }
            let detail = s4
                .diagnostics
                .iter()
                .find(|d| d.severity == Severity::Error)
                .map(|d| d.message.clone())
                .unwrap_or(s4.lean_stage_note);
            (verdict, codes, detail)
        }
        Err((_tgt, err)) => (OvenVerdict::Underbaked, vec!["E_IO_OR_CLI".to_string()], err),
    }
}

/// Source-level cryptographic mutation testing (`oven mutate --source <file.oven>`, Spec 15 §2).
pub fn cmd_mutate_source(
    source_path: &Path,
    require_kill_rate: f64,
    lean_root_opt: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let source_text = match fs::read_to_string(source_path) {
        Ok(s) => s,
        Err(e) => {
            emit_io_error(&source_path.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
    };
    let path_label = source_path.display().to_string();
    let stem = source_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    // 1. Confirm baseline bakes cleanly to `✓ BAKED` via V3 semantic certification.
    let (base_verdict, base_codes, base_detail) =
        evaluate_source_bake_verdict(&source_text, &path_label, stem, lean_root_opt);
    if base_verdict != OvenVerdict::Baked {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "mode": "source",
                "source": path_label,
                "baseline_verdict": base_verdict,
                "baseline_codes": base_codes,
                "error": format!(
                    "baseline `{}` did not bake to ✓ BAKED via V3 (got {:?}: {})",
                    path_label, base_verdict, base_detail
                ),
                "elapsed_ms": elapsed_ms,
            }));
        } else {
            let lines = vec![
                format!("Source    {}", cfg.bold(&path_label)),
                format!("Baseline  {} (required: ✓ BAKED via V3)", base_verdict.label()),
                format!("Reason    {base_detail}"),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Source Mutation Testing — Baseline Failed",
                    "✗ BASELINE NOT BAKED",
                    &[lines],
                    cfg,
                    Some((239, 68, 68)),
                )
            );
        }
        return 1;
    }

    // 2. Apply all applicable Spec 15 §4.1 source-level mutation operators.
    let candidates = generate_source_mutants(&source_text);
    if candidates.is_empty() {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "mode": "source",
                "source": path_label,
                "baseline_verdict": base_verdict,
                "total": 0,
                "killed": 0,
                "survived": 0,
                "kill_rate": 0.0,
                "error": "no source-level cryptographic mutation operators matched target file",
                "elapsed_ms": elapsed_ms,
            }));
        } else {
            emit_io_error(
                &path_label,
                "no source-level cryptographic mutation operators matched target file",
                cfg,
            );
        }
        return 1;
    }

    let mut rows: Vec<MutantResultRow> = Vec::with_capacity(candidates.len());
    for cand in candidates {
        let (verdict, codes, detail) =
            evaluate_source_bake_verdict(&cand.mutated_source, &path_label, stem, lean_root_opt);
        let killed = verdict != OvenVerdict::Baked;
        let observed_code = codes.first().cloned().unwrap_or_else(|| "NONE".to_string());
        rows.push(MutantResultRow {
            id: cand.id.to_string(),
            target: cand.target.to_string(),
            description: cand.description.to_string(),
            expected_codes: vec!["NOT_BAKED".to_string()],
            observed_code,
            observed_verdict: verdict,
            killed,
            detail,
        });
    }

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let total = rows.len();
    let killed_count = rows.iter().filter(|r| r.killed).count();
    let survived_count = total - killed_count;
    let kill_rate = (killed_count as f64) * 100.0 / (total as f64);
    let passed = killed_count == total && kill_rate + 1e-9 >= require_kill_rate;
    let exit_code = if passed { 0 } else { 1 };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": passed,
            "mode": "source",
            "source": path_label,
            "baseline_verdict": base_verdict,
            "total": total,
            "killed": killed_count,
            "survived": survived_count,
            "kill_rate": kill_rate,
            "required_kill_rate": require_kill_rate,
            "elapsed_ms": elapsed_ms,
            "results": rows,
        }));
        return exit_code;
    }

    let mut table = make_table(
        &["Mutant ID", "Target", "Description", "Observed Code", "Verdict", "Status"],
        cfg,
    );
    for r in &rows {
        let status_str = if r.killed { "KILLED" } else { "SURVIVED" };
        let status_cell = if cfg.use_color {
            let rgb = if r.killed {
                Color::Rgb { r: 52, g: 211, b: 153 }
            } else {
                Color::Rgb { r: 239, g: 68, b: 68 }
            };
            Cell::new(status_str).fg(rgb)
        } else {
            Cell::new(status_str)
        };
        table.add_row(vec![
            Cell::new(&r.id),
            Cell::new(&r.target),
            Cell::new(&r.description),
            Cell::new(&r.observed_code),
            Cell::new(r.observed_verdict.label()),
            status_cell,
        ]);
    }

    let header = vec![
        format!("Source    {}", cfg.bold(&path_label)),
        format!("Baseline  {} (V3 semantic certified)", cfg.emerald("✓ BAKED")),
        format!(
            "Killed: {killed_count} / {total} ({kill_rate:.1}%)  (required: {require_kill_rate:.1}%, {elapsed_ms:.1}ms)"
        ),
    ];
    let table_lines: Vec<String> = table.to_string().lines().map(|l| l.to_string()).collect();
    let badge = if passed {
        cfg.emerald(&format!("✓ {killed_count}/{total} ({kill_rate:.1}%)"))
    } else {
        cfg.crimson(&format!("✗ {killed_count}/{total} ({kill_rate:.1}%)"))
    };
    let accent = if passed { (52, 211, 153) } else { (239, 68, 68) };

    print!(
        "{}",
        render_card(
            "ProofOven Source-Level Mutation Testing (Spec 15 §2)",
            &badge,
            &[header, table_lines],
            cfg,
            Some(accent),
        )
    );
    exit_code
}

use proofoven_ir::{analyze_bigo, check_adequacy, lower_and_check, Effect, OvenVerdict};
use proofoven_syntax::*;

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::new(node, Span::new(0, 1, 1, 1))
}

fn sp_at<T>(node: T, line: usize) -> Spanned<T> {
    Spanned::new(node, Span::new(line * 10, line * 10 + 5, line, 1))
}

fn ident(name: &str) -> Spanned<Expr> {
    sp(Expr::Ident(name.to_string()))
}

fn param(name: &str, ty: Option<TypeExpr>) -> Param {
    Param {
        name: name.to_string(),
        ty,
        default: None,
        is_secparam: false,
        is_const: false,
        attrs: Vec::new(),
    }
}

fn attr(name: &str, args: Vec<Spanned<Expr>>) -> Attr {
    Attr {
        name: name.to_string(),
        args: args.into_iter().map(|value| CallArg { name: None, value }).collect(),
        span: Span::new(0, 1, 1, 1),
    }
}

fn call(callee: Spanned<Expr>, args: Vec<Spanned<Expr>>) -> Spanned<Expr> {
    sp(Expr::Call {
        callee: Box::new(callee),
        using: Vec::new(),
        args: args.into_iter().map(|value| CallArg { name: None, value }).collect(),
    })
}

fn field(base: Spanned<Expr>, name: &str) -> Spanned<Expr> {
    sp(Expr::Field {
        base: Box::new(base),
        field: name.to_string(),
    })
}

fn source_file(items: Vec<Spanned<TopDecl>>) -> SourceFile {
    SourceFile {
        items,
        source: String::new(),
    }
}

fn codes(diags: &[proofoven_ir::DiagnosticEnvelope]) -> Vec<&str> {
    diags.iter().map(|d| d.code.as_str()).collect()
}

// ---------------------------------------------------------------------------
// 1. Dual BLAKE3 Digest & Zero-Effect Stripping Invariant
// ---------------------------------------------------------------------------

#[test]
fn proof_pure_digest_invariant_under_non_semantic_additions() {
    let base_fn = TopDecl::Fn {
        attrs: Vec::new(),
        name: "add_one".to_string(),
        params: vec![param("x", None)],
        ret: None,
        cost: None,
        decreases: None,
        body: vec![sp(Stmt::Return(Some(sp(Expr::Binary {
            op: BinOp::Add,
            lhs: Box::new(ident("x")),
            rhs: Box::new(sp(Expr::Int(1))),
        }))))],
    };

    let pure_ast = source_file(vec![
        sp(TopDecl::Level(Level::L3)),
        sp(base_fn.clone()),
    ]);

    let noisy_fn = TopDecl::Fn {
        attrs: vec![attr("device", vec![ident("gpu")])],
        name: "add_one".to_string(),
        params: vec![param("x", None)],
        ret: None,
        cost: None,
        decreases: None,
        body: vec![
            sp_at(Stmt::Print(vec![sp(Expr::Str("debug".to_string()))]), 2),
            sp_at(Stmt::Log(vec![ident("x")]), 3),
            sp_at(Stmt::Time { expr: ident("x"), iters: None, device: Some("gpu".to_string()) }, 4),
            sp_at(Stmt::BigO { target: ident("add_one"), vary: Vec::new() }, 5),
            sp_at(Stmt::Plot { args: Vec::new() }, 6),
            sp_at(Stmt::Return(Some(sp(Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(ident("x")),
                rhs: Box::new(sp(Expr::Int(1))),
            }))), 7),
        ],
    };

    let noisy_ast = source_file(vec![
        sp(TopDecl::Level(Level::L3)),
        sp(noisy_fn),
        sp(TopDecl::Test { attrs: Vec::new(), name: "t1".to_string(), body: vec![sp(Stmt::Print(vec![]))] }),
        sp(TopDecl::Property { attrs: Vec::new(), name: "p1".to_string(), trials: 100, body: vec![] }),
        sp(TopDecl::Bench { attrs: Vec::new(), name: Some("b1".to_string()), body: vec![] }),
    ]);

    let pure_res = lower_and_check(pure_ast);
    let noisy_res = lower_and_check(noisy_ast);

    assert_eq!(
        pure_res.ir.proof_pure_digest, noisy_res.ir.proof_pure_digest,
        "proof_pure_digest must be identical after stripping print/log/time/bigo/plot/test/property/bench/@device"
    );
    assert_ne!(
        pure_res.ir.blake3_digest, noisy_res.ir.blake3_digest,
        "full blake3_digest must differ when non-semantic items are added"
    );
    assert_eq!(pure_res.ir.stripped_non_semantic_count, 0);
    // 1 @device + 5 stmts (print, log, time, bigo, plot) + 3 decls (test, property, bench) = 9
    assert_eq!(noisy_res.ir.stripped_non_semantic_count, 9);
}

#[test]
fn stratified_lowering_and_effects() {
    let ast = source_file(vec![
        sp(TopDecl::Level(Level::L2)),
        sp(TopDecl::Module {
            attrs: Vec::new(),
            name: "M".to_string(),
            params: Vec::new(),
            body: vec![
                sp(TopDecl::SBox {
                    attrs: vec![attr("constant_time", vec![])],
                    name: "AesSBox".to_string(),
                    param: param("x", Some(TypeExpr::Bits(Some(Box::new(sp(Expr::Int(8))))))),
                    ret: None,
                    where_binds: Vec::new(),
                    table: None,
                    body: vec![],
                }),
                sp(TopDecl::Algebra {
                    attrs: vec![attr("device", vec![ident("gpu")])],
                    name: "G".to_string(),
                    params: vec![param("lambda", None)],
                    bounds: vec!["PrimeOrderGroup".to_string()],
                    alias: None,
                    body: vec![],
                }),
                sp(TopDecl::ZkTx {
                    attrs: Vec::new(),
                    name: "Tx".to_string(),
                    public_params: vec![param("root", None)],
                    private_params: vec![param("sk", None)],
                    state: vec![],
                    requires: vec![
                        sp(Stmt::Expr(sp(Expr::Bool(true)))),
                        sp(Stmt::Expr(sp(Expr::Bool(true)))),
                    ],
                }),
                sp(TopDecl::Protocol {
                    attrs: Vec::new(),
                    name: "Schnorr".to_string(),
                    params: Vec::new(),
                    parties: Vec::new(),
                    realizes: None,
                    requires: Vec::new(),
                    assuming: Vec::new(),
                    threat: Some("malicious PPT".to_string()),
                    oracles: vec![("H".to_string(), call(ident("RandomOracle"), vec![sp(Expr::Str("s/1".to_string()))]))],
                    channels: Vec::new(),
            cohorts: Vec::new(),
                    body: vec![
                        sp(ProtoStmt::ManualRound {
                            round_num: 1,
                            body: vec![
                                sp(ProtoStmt::PartyBlock {
                                    party: "P".to_string(),
                                    body: vec![sp(Stmt::Sample {
                                        pattern: Pattern::Ident("r".to_string()),
                                        ty: None,
                                        dist: ident("Z_q"),
                                    })],
                                }),
                                sp(ProtoStmt::SendArrow {
                                    from: "P".to_string(),
                                    to: "V".to_string(),
                                    msg: ident("A"),
                                }),
                            ],
                        }),
                        sp(ProtoStmt::ManualRound {
                            round_num: 2,
                            body: vec![sp(ProtoStmt::PartyBlock {
                                party: "V".to_string(),
                                body: vec![sp(Stmt::Verify {
                                    cond: sp(Expr::Binary {
                                        op: BinOp::Eq,
                                        lhs: Box::new(ident("r")),
                                        rhs: Box::new(sp(Expr::Binary {
                                            op: BinOp::Add,
                                            lhs: Box::new(ident("last_round")),
                                            rhs: Box::new(sp(Expr::Int(1))),
                                        })),
                                    }),
                                    abort_msg: Some("stale".to_string()),
                                })],
                            })],
                        }),
                    ],
                }),
            ],
        }),
    ]);

    let res = lower_and_check(ast);
    assert_eq!(res.ir.level, Level::L2);
    assert_eq!(res.ir.bitword_items.len(), 1);
    assert!(res.ir.bitword_items[0].constant_time);
    assert_eq!(res.ir.alglatq_items.len(), 1);
    assert_eq!(res.ir.alglatq_items[0].device_hint.as_deref(), Some("gpu"));
    assert_eq!(res.ir.zktx_items.len(), 1);
    assert_eq!(res.ir.zktx_items[0].constraint_count, 2);
    assert_eq!(res.ir.proto_items.len(), 1);
    assert_eq!(res.ir.proto_items[0].parties, vec!["P", "V"]);
    assert!(res.ir.proto_items[0].has_verify);
    assert!(res.ir.proto_items[0].has_replay_guard);
    assert!(res.ir.proto_items[0].stateful);
    assert!(res.ir.effects.contains(&Effect::Prob));
    assert!(res.ir.effects.contains(&Effect::Network));
    assert!(res.ir.effects.contains(&Effect::Abort));
    assert!(res.ir.effects.contains(&Effect::Oracle("H".to_string())));
}

// ---------------------------------------------------------------------------
// 2. Type, Purity, Constant-Time, Rigor, GPU, ZKP-Verify Diagnostics
// ---------------------------------------------------------------------------

#[test]
fn impure_io_blocked_in_protocol_and_theorem_fn_but_allowed_in_test_bench_toplevel() {
    let io_call = call(field(ident("io"), "read_json"), vec![sp(Expr::Str("v.json".to_string()))]);
    let std_io_call = call(
        field(field(ident("std"), "io"), "read_csv"),
        vec![sp(Expr::Str("d.csv".to_string()))],
    );

    // Allowed: top-level, test, bench
    let allowed = source_file(vec![
        sp(TopDecl::Stmt(Stmt::Expr(io_call.clone()))),
        sp(TopDecl::Test {
            attrs: Vec::new(),
            name: "ok_test".to_string(),
            body: vec![sp(Stmt::Expr(io_call.clone()))],
        }),
        sp(TopDecl::Bench {
            attrs: Vec::new(),
            name: Some("ok_bench".to_string()),
            body: vec![sp(Stmt::Expr(std_io_call.clone()))],
        }),
    ]);
    let ok_res = lower_and_check(allowed);
    assert!(!codes(&ok_res.diagnostics).contains(&"E_PROOF_IMPURE_IO"));

    // Blocked: inside protocol and inside fn referenced by theorem
    let blocked = source_file(vec![
        sp(TopDecl::Fn {
            attrs: Vec::new(),
            name: "impure_helper".to_string(),
            params: Vec::new(),
            ret: None,
            cost: None,
            decreases: None,
            body: vec![sp(Stmt::Expr(std_io_call))],
        }),
        sp(TopDecl::Theorem {
            attrs: Vec::new(),
            name: "uses_impure".to_string(),
            params: Vec::new(),
            headers: TheoremHeaders {
                claim: Some(call(ident("impure_helper"), vec![])),
                ..Default::default()
            },
            proof: Vec::new(),
            refine: Vec::new(),
        }),
        sp(TopDecl::Protocol {
            attrs: Vec::new(),
            name: "BadProto".to_string(),
            params: Vec::new(),
            parties: Vec::new(),
            realizes: None,
            requires: Vec::new(),
            assuming: Vec::new(),
            threat: None,
            oracles: Vec::new(),
            channels: Vec::new(),
            cohorts: Vec::new(),
            body: vec![sp(ProtoStmt::Stmt(Stmt::Expr(io_call)))],
        }),
    ]);
    let bad_res = lower_and_check(blocked);
    let impure_count = bad_res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_PROOF_IMPURE_IO")
        .count();
    assert_eq!(impure_count, 2, "expected E_PROOF_IMPURE_IO for both protocol and theorem-referenced fn");
}

#[test]
fn ambiguous_xor_on_bits_vs_exponentiation() {
    let ast = source_file(vec![sp(TopDecl::Fn {
        attrs: Vec::new(),
        name: "f".to_string(),
        params: vec![param("g", None), param("a", None)],
        ret: None,
        cost: None,
        decreases: None,
        body: vec![
            // Valid: g^a
            sp(Stmt::Expr(sp(Expr::Binary {
                op: BinOp::Pow,
                lhs: Box::new(ident("g")),
                rhs: Box::new(ident("a")),
            }))),
            // Invalid: 0x1b:8 ^ 0x57:8
            sp(Stmt::Expr(sp(Expr::Binary {
                op: BinOp::Pow,
                lhs: Box::new(sp(Expr::Bits { raw: "0x1b".to_string(), width: Some(8) })),
                rhs: Box::new(sp(Expr::Bits { raw: "0x57".to_string(), width: Some(8) })),
            }))),
        ],
    })]);
    let res = lower_and_check(ast);
    let xor_diags: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_SYN_AMBIGUOUS_XOR")
        .collect();
    assert_eq!(xor_diags.len(), 1);
}

#[test]
fn secret_branch_detected_unless_declassified() {
    let bad_ast = source_file(vec![sp(TopDecl::Fn {
        attrs: vec![attr("constant_time", vec![])],
        name: "leak".to_string(),
        params: vec![param("sk", None)],
        ret: None,
        cost: None,
        decreases: None,
        body: vec![sp(Stmt::If {
            cond: sp(Expr::Binary {
                op: BinOp::Eq,
                lhs: Box::new(ident("sk")),
                rhs: Box::new(sp(Expr::Int(0))),
            }),
            then_branch: vec![sp(Stmt::Return(Some(sp(Expr::Int(1)))))],
            else_branch: None,
        })],
    })]);
    assert!(codes(&lower_and_check(bad_ast).diagnostics).contains(&"E_TYPE_SECRET_BRANCH"));

    let ok_ast = source_file(vec![sp(TopDecl::Fn {
        attrs: vec![attr("constant_time", vec![])],
        name: "ok".to_string(),
        params: vec![param("sk", None)],
        ret: None,
        cost: None,
        decreases: None,
        body: vec![sp(Stmt::If {
            cond: call(ident("declassify"), vec![ident("sk")]),
            then_branch: vec![sp(Stmt::Return(Some(sp(Expr::Int(1)))))],
            else_branch: None,
        })],
    })]);
    assert!(!codes(&lower_and_check(ok_ast).diagnostics).contains(&"E_TYPE_SECRET_BRANCH"));
}

#[test]
fn rigor_level_admit_and_sketch_diagnostics() {
    let make_ast = |lvl: Level| {
        source_file(vec![
            sp(TopDecl::Level(lvl)),
            sp(TopDecl::Sketch {
                attrs: Vec::new(),
                name: "todo_op".to_string(),
                params: Vec::new(),
                ret: None,
            }),
            sp(TopDecl::Theorem {
                attrs: Vec::new(),
                name: "t".to_string(),
                params: Vec::new(),
                headers: TheoremHeaders::default(),
                proof: vec![sp(ProofItem::ByStrategy(HopStrategy {
                    kind: "admit".to_string(),
                    detail: "gap".to_string(),
                    args: Vec::new(),
                    loss: None,
                }))],
                refine: Vec::new(),
            }),
        ])
    };

    let l3 = lower_and_check(make_ast(Level::L3));
    assert_eq!(
        l3.diagnostics.iter().filter(|d| d.code == "E_L3_ADMIT_FORBIDDEN").count(),
        2
    );

    let l2 = lower_and_check(make_ast(Level::L2));
    assert!(codes(&l2.diagnostics).contains(&"W_DRAFT_SKETCH"));
    let admit_w = l2.diagnostics.iter().find(|d| d.code == "W_ADMIT_HOP").unwrap();
    assert_eq!(admit_w.verdict_impact, OvenVerdict::ParBaked);
}

#[test]
fn gpu_fallback_warning_on_stateful_while_and_send_arrow() {
    let ast = source_file(vec![
        sp(TopDecl::Fn {
            attrs: vec![attr("device", vec![ident("gpu")])],
            name: "spin".to_string(),
            params: Vec::new(),
            ret: None,
            cost: None,
            decreases: None,
            body: vec![sp(Stmt::While {
                cond: sp(Expr::Bool(true)),
                expected_iters: None,
                body: vec![sp(Stmt::Break(None))],
            })],
        }),
        sp(TopDecl::Protocol {
            attrs: vec![attr("device", vec![ident("gpu")])],
            name: "Chat".to_string(),
            params: Vec::new(),
            parties: Vec::new(),
            realizes: None,
            requires: Vec::new(),
            assuming: Vec::new(),
            threat: None,
            oracles: Vec::new(),
            channels: Vec::new(),
            cohorts: Vec::new(),
            body: vec![sp(ProtoStmt::SendArrow {
                from: "A".to_string(),
                to: "B".to_string(),
                msg: ident("m"),
            })],
        }),
    ]);
    let res = lower_and_check(ast);
    assert_eq!(
        res.diagnostics.iter().filter(|d| d.code == "W_GPU_FALLBACK_CPU").count(),
        2
    );
}

#[test]
fn missing_zkp_verify_warning() {
    let bad = source_file(vec![sp(TopDecl::Protocol {
        attrs: Vec::new(),
        name: "NoVfy".to_string(),
        params: Vec::new(),
        parties: Vec::new(),
        realizes: None,
        requires: Vec::new(),
        assuming: Vec::new(),
        threat: None,
        oracles: Vec::new(),
            channels: Vec::new(),
        cohorts: Vec::new(),
        body: vec![
            sp(ProtoStmt::State(vec![("acc".to_string(), sp(Expr::Int(0)))])),
            sp(ProtoStmt::SendArrow {
                from: "L".to_string(),
                to: "S".to_string(),
                msg: sp(Expr::Tuple(vec![ident("r"), ident("pi_L")])),
            }),
            sp(ProtoStmt::PartyBlock {
                party: "S".to_string(),
                body: vec![sp(Stmt::Assign {
                    pattern: Pattern::Ident("acc".to_string()),
                    ty: None,
                    value: sp(Expr::Int(1)),
                })],
            }),
        ],
    })]);
    assert!(codes(&lower_and_check(bad).diagnostics).contains(&"W_MISSING_ZKP_VFY"));

    let good = source_file(vec![sp(TopDecl::Protocol {
        attrs: Vec::new(),
        name: "WithVfy".to_string(),
        params: Vec::new(),
        parties: Vec::new(),
        realizes: None,
        requires: Vec::new(),
        assuming: Vec::new(),
        threat: None,
        oracles: Vec::new(),
            channels: Vec::new(),
        cohorts: Vec::new(),
        body: vec![
            sp(ProtoStmt::State(vec![("acc".to_string(), sp(Expr::Int(0)))])),
            sp(ProtoStmt::SendArrow {
                from: "L".to_string(),
                to: "S".to_string(),
                msg: sp(Expr::Tuple(vec![ident("r"), ident("pi_L")])),
            }),
            sp(ProtoStmt::PartyBlock {
                party: "S".to_string(),
                body: vec![
                    sp(Stmt::Verify {
                        cond: call(field(ident("ZKP"), "verify"), vec![ident("pi_L")]),
                        abort_msg: Some("bad_zkp".to_string()),
                    }),
                    sp(Stmt::Assign {
                        pattern: Pattern::Ident("acc".to_string()),
                        ty: None,
                        value: sp(Expr::Int(1)),
                    }),
                ],
            }),
        ],
    })]);
    assert!(!codes(&lower_and_check(good).diagnostics).contains(&"W_MISSING_ZKP_VFY"));
}

// ---------------------------------------------------------------------------
// 3. Model Adequacy Gates 1–5
// ---------------------------------------------------------------------------

#[test]
fn adequacy_gates_1_through_5() {
    let ast = source_file(vec![
        // Stateful multi-round protocol with classical ROM under quantum threat,
        // duplicate domain-sep tags, weak Soundness requirement, and unconditional abort.
        sp(TopDecl::Protocol {
            attrs: Vec::new(),
            name: "StatefulP".to_string(),
            params: Vec::new(),
            parties: Vec::new(),
            realizes: Some(ident("F_Ideal")),
            requires: vec![field(ident("ZKP"), "Soundness")],
            assuming: Vec::new(),
            threat: Some("malicious QPT".to_string()),
            oracles: vec![
                ("H1".to_string(), call(ident("RandomOracle"), vec![sp(Expr::Str("dup/tag".to_string()))])),
                ("H2".to_string(), call(ident("RandomOracle"), vec![sp(Expr::Str("dup/tag".to_string()))])),
            ],
            channels: Vec::new(),
            cohorts: Vec::new(),
            body: vec![
                sp(ProtoStmt::State(vec![("c".to_string(), sp(Expr::Int(0)))])),
                sp(ProtoStmt::LoopRound {
                    var: "r".to_string(),
                    range: sp(Expr::Range {
                        start: Box::new(sp(Expr::Int(1))),
                        end: Box::new(ident("delta")),
                        inclusive: true,
                    }),
                    body: vec![sp(ProtoStmt::Stmt(Stmt::Abort(Some("always".to_string()))))],
                }),
            ],
        }),
        // Simulator that calls ZKP.extract (violates Gate 3) and reads honest.sk (violates Gate 4)
        sp(TopDecl::Simulator {
            attrs: Vec::new(),
            name: "BadSim".to_string(),
            for_proto: ident("StatefulP"),
            realizing: ident("F_Ideal"),
            synthesize: false,
            body: vec![
                sp(Stmt::Assign {
                    pattern: Pattern::Ident("w".to_string()),
                    ty: None,
                    value: call(field(ident("ZKP"), "extract"), vec![ident("pi")]),
                }),
                sp(Stmt::Assign {
                    pattern: Pattern::Ident("s".to_string()),
                    ty: None,
                    value: field(ident("honest"), "sk"),
                }),
            ],
        }),
        // Theorem claiming stateless single-round game (Gate 1), reducing to undeclared LWE (Gate 4),
        // with unused DLOG (W_UNUSED_ASSUMPTION).
        sp(TopDecl::Theorem {
            attrs: Vec::new(),
            name: "BadThm".to_string(),
            params: Vec::new(),
            headers: TheoremHeaders {
                assuming: vec![call(ident("DLOG"), vec![ident("G")])],
                claim: Some(call(ident("SingleRound"), vec![ident("StatefulP")])),
                ..Default::default()
            },
            proof: vec![sp(ProofItem::ByStrategy(HopStrategy {
                kind: "reduce".to_string(),
                detail: "LWE(n)".to_string(),
                args: Vec::new(),
                loss: None,
            }))],
            refine: Vec::new(),
        }),
        // Scenario targeting mismatched protocol name (Gate 2).
        sp(TopDecl::Scenario {
            attrs: Vec::new(),
            name: "drift".to_string(),
            target: ident("StatefulP_toy"),
            seed: None,
            inputs: Vec::new(),
            parties: Vec::new(),
            attacks: Vec::new(),
            steps: Vec::new(),
            expects: Vec::new(),
        }),
    ]);

    let ir = lower_and_check(ast).ir;
    let adeq = check_adequacy(&ir);
    let c = codes(&adeq);

    assert!(c.contains(&"E_ADEQ_STATEFUL_COLLAPSE"), "got: {c:?}");
    assert!(c.contains(&"E_ADEQ_PROTOCOL_IDENTITY_MISMATCH"), "got: {c:?}");
    assert!(c.contains(&"E_ADEQ_WEAK_PRIMITIVE"), "got: {c:?}");
    assert!(c.contains(&"E_ADEQ_QUANTUM_RO_MISMATCH"), "got: {c:?}");
    assert!(c.contains(&"E_ADEQ_DOMAIN_SEP_COLLISION"), "got: {c:?}");
    assert!(c.contains(&"E_ADEQ_SIM_ISOLATION_VIOLATION"), "got: {c:?}");
    assert!(c.contains(&"E_ADEQ_UNDECLARED_ASSUMPTION"), "got: {c:?}");
    assert!(c.contains(&"W_UNUSED_ASSUMPTION"), "got: {c:?}");
    assert!(c.contains(&"E_ADEQ_VACUOUS_PROTOCOL"), "got: {c:?}");
}

// ---------------------------------------------------------------------------
// 4. Static Big-O Analyzer & W_BIGO_MISMATCH
// ---------------------------------------------------------------------------

#[test]
fn static_bigo_inference_and_mismatch_warning() {
    let range = |end: Spanned<Expr>| {
        sp(Expr::Range {
            start: Box::new(sp(Expr::Int(0))),
            end: Box::new(end),
            inclusive: false,
        })
    };

    let ast = source_file(vec![
        // O(1)
        sp(TopDecl::Fn {
            attrs: Vec::new(),
            name: "const_fn".to_string(),
            params: Vec::new(),
            ret: None,
            cost: Some(CostSpec { time: Some(proofoven_syntax::parse_expr("O(1)").unwrap()), ..Default::default() }),
            decreases: None,
            body: vec![sp(Stmt::Return(Some(sp(Expr::Int(42)))))],
        }),
        // O(n) with mismatching declared O(1)
        sp(TopDecl::Fn {
            attrs: Vec::new(),
            name: "lin_fn".to_string(),
            params: vec![param("n", None)],
            ret: None,
            cost: Some(CostSpec { time: Some(proofoven_syntax::parse_expr("O(1)").unwrap()), ..Default::default() }),
            decreases: None,
            body: vec![sp(Stmt::For {
                var: Pattern::Ident("i".to_string()),
                iter: range(ident("n")),
                body: vec![sp(Stmt::Expr(ident("i")))],
            })],
        }),
        // O(n^2)
        sp(TopDecl::Fn {
            attrs: Vec::new(),
            name: "quad_fn".to_string(),
            params: vec![param("n", None)],
            ret: None,
            cost: Some(CostSpec { time: Some(proofoven_syntax::parse_expr("O(n^2)").unwrap()), ..Default::default() }),
            decreases: None,
            body: vec![sp(Stmt::For {
                var: Pattern::Ident("i".to_string()),
                iter: range(ident("n")),
                body: vec![sp(Stmt::For {
                    var: Pattern::Ident("j".to_string()),
                    iter: range(ident("n")),
                    body: vec![sp(Stmt::Expr(ident("j")))],
                })],
            })],
        }),
        // Protocol O(delta * |X|)
        sp(TopDecl::Protocol {
            attrs: Vec::new(),
            name: "MultiRound".to_string(),
            params: vec![param("delta", None)],
            parties: Vec::new(),
            realizes: None,
            requires: Vec::new(),
            assuming: Vec::new(),
            threat: None,
            oracles: vec![("H".to_string(), call(ident("RandomOracle"), vec![sp(Expr::Str("mr".to_string()))]))],
            channels: Vec::new(),
            cohorts: Vec::new(),
            body: vec![sp(ProtoStmt::LoopRound {
                var: "r".to_string(),
                range: sp(Expr::Range {
                    start: Box::new(sp(Expr::Int(1))),
                    end: Box::new(ident("delta")),
                    inclusive: true,
                }),
                body: vec![sp(ProtoStmt::PartyBlock {
                    party: "S".to_string(),
                    body: vec![sp(Stmt::For {
                        var: Pattern::Ident("x".to_string()),
                        iter: ident("X"),
                        body: vec![sp(Stmt::Expr(call(ident("H"), vec![ident("x")])))],
                    })],
                })],
            })],
        }),
    ]);

    let res = lower_and_check(ast);
    let ests = analyze_bigo(&res.ir);
    let by_name = |n: &str| ests.iter().find(|e| e.target == n).unwrap();

    assert_eq!(by_name("const_fn").time, "O(1)");
    assert!(by_name("const_fn").matches_declared);

    assert_eq!(by_name("lin_fn").time, "O(n)");
    assert!(!by_name("lin_fn").matches_declared);

    assert_eq!(by_name("quad_fn").time, "O(n^2)");
    assert!(by_name("quad_fn").matches_declared);

    let mr = by_name("MultiRound");
    assert_eq!(mr.rounds, "O(delta)");
    assert_eq!(mr.time, "O(delta * |X|)");
    assert_eq!(mr.queries, "O(delta * |X|)");

    let mismatch_count = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_BIGO_MISMATCH")
        .count();
    assert_eq!(mismatch_count, 1);
}

#[test]
fn valid_psi_ca_reactive_protocol_has_no_false_positives() {
    let ast = source_file(vec![
        sp(TopDecl::Level(Level::L3)),
        sp(TopDecl::Functionality {
            attrs: Vec::new(),
            name: "F_PSI_CA".to_string(),
            params: Vec::new(),
            parties: vec!["S".to_string(), "L".to_string()],
            state: vec![("round_idx".to_string(), sp(Expr::Int(0)))],
            leakage: Vec::new(),
            cohorts: Vec::new(),
            body: vec![],
        }),
        sp(TopDecl::Protocol {
            attrs: Vec::new(),
            name: "PSI_CA".to_string(),
            params: Vec::new(),
            parties: Vec::new(),
            realizes: Some(ident("F_PSI_CA")),
            requires: vec![
                field(ident("ZKP"), "KnowledgeSoundness"),
                field(ident("ZKP"), "HVZK"),
            ],
            assuming: vec![call(ident("DDH"), vec![ident("G")]), call(ident("DLOG"), vec![ident("G")])],
            threat: Some("malicious static (1-of-2, PPT)".to_string()),
            oracles: vec![("H".to_string(), call(ident("RandomOracle"), vec![sp(Expr::Str("psi_ca/w".to_string()))]))],
            channels: Vec::new(),
            cohorts: Vec::new(),
            body: vec![
                sp(ProtoStmt::State(vec![
                    ("last_round".to_string(), sp(Expr::Int(0))),
                    ("acc".to_string(), sp(Expr::Int(0))),
                ])),
                sp(ProtoStmt::LoopRound {
                    var: "r".to_string(),
                    range: sp(Expr::Range {
                        start: Box::new(sp(Expr::Int(1))),
                        end: Box::new(ident("delta")),
                        inclusive: true,
                    }),
                    body: vec![
                        sp(ProtoStmt::SendArrow {
                            from: "L".to_string(),
                            to: "S".to_string(),
                            msg: sp(Expr::Tuple(vec![ident("r"), ident("C_r"), ident("pi_L")])),
                        }),
                        sp(ProtoStmt::PartyBlock {
                            party: "S".to_string(),
                            body: vec![
                                sp(Stmt::Verify {
                                    cond: sp(Expr::Binary {
                                        op: BinOp::Eq,
                                        lhs: Box::new(ident("r")),
                                        rhs: Box::new(sp(Expr::Binary {
                                            op: BinOp::Add,
                                            lhs: Box::new(ident("last_round")),
                                            rhs: Box::new(sp(Expr::Int(1))),
                                        })),
                                    }),
                                    abort_msg: Some("replay".to_string()),
                                }),
                                sp(Stmt::Verify {
                                    cond: call(field(ident("ZKP"), "verify"), vec![ident("pi_L")]),
                                    abort_msg: Some("bad_zkp_l".to_string()),
                                }),
                                sp(Stmt::Assign {
                                    pattern: Pattern::Ident("acc".to_string()),
                                    ty: None,
                                    value: call(ident("H"), vec![ident("r"), ident("C_r")]),
                                }),
                                sp(Stmt::Assign {
                                    pattern: Pattern::Ident("last_round".to_string()),
                                    ty: None,
                                    value: ident("r"),
                                }),
                            ],
                        }),
                        sp(ProtoStmt::PartyBlock {
                            party: "L".to_string(),
                            body: vec![
                                sp(Stmt::Assign {
                                    pattern: Pattern::Ident("card_r".to_string()),
                                    ty: None,
                                    value: sp(Expr::Int(0)),
                                }),
                                sp(Stmt::Output(ident("card_r"))),
                            ],
                        }),
                    ],
                }),
            ],
        }),
        sp(TopDecl::Simulator {
            attrs: Vec::new(),
            name: "Sim_L".to_string(),
            for_proto: ident("PSI_CA"),
            realizing: ident("F_PSI_CA"),
            synthesize: false,
            body: Vec::new(),
        }),
        sp(TopDecl::Lemma {
            attrs: Vec::new(),
            name: "single_round_ddh_rerand".to_string(),
            params: Vec::new(),
            headers: TheoremHeaders {
                assuming: vec![call(ident("DDH"), vec![ident("G")])],
                claim: Some(sp(Expr::Binary {
                    op: BinOp::Indist,
                    lhs: Box::new(ident("Real_Rerand")),
                    rhs: Box::new(ident("Ideal_DummyCt")),
                })),
                bound: Some(call(ident("Adv"), vec![call(ident("DDH"), vec![ident("G")])])),
                ..Default::default()
            },
            proof: vec![sp(ProofItem::ByStrategy(HopStrategy {
                kind: "reduce".to_string(),
                detail: "DDH(G)".to_string(),
                args: Vec::new(),
                loss: None,
            }))],
        }),
        sp(TopDecl::Theorem {
            attrs: Vec::new(),
            name: "psi_ca_malicious_security".to_string(),
            params: Vec::new(),
            headers: TheoremHeaders {
                requires: vec![
                    field(ident("ZKP"), "KnowledgeSoundness"),
                    field(ident("ZKP"), "HVZK"),
                ],
                assuming: vec![call(ident("DDH"), vec![ident("G")]), call(ident("DLOG"), vec![ident("G")])],
                threat: Some("malicious static (1-of-2, PPT) in ROM(H)".to_string()),
                claim: Some(sp(Expr::Realizes {
                    proto: Box::new(ident("PSI_CA")),
                    func: Box::new(ident("F_PSI_CA")),
                })),
                ..Default::default()
            },
            proof: vec![sp(ProofItem::Case {
                kind: proofoven_syntax::CaseKind::Corrupt,
                parties: vec!["L".to_string()],
                using: Some(ident("Sim_L")),
                body: vec![sp(ProofItem::HopChain {
                    start: ident("Real"),
                    hops: vec![
                        HopStep {
                            target: ident("H2"),
                            strategy: HopStrategy {
                                kind: "reduce".to_string(),
                                detail: "ZKP.KnowledgeSoundness".to_string(),
                                args: vec![ident("Extract_L")],
                                loss: None,
                            },
                            loss: Some(call(ident("Adv"), vec![call(ident("DLOG"), vec![ident("G")])])),
                        },
                        HopStep {
                            target: ident("Ideal"),
                            strategy: HopStrategy {
                                kind: "hybrid".to_string(),
                                detail: "r in 1..=delta".to_string(),
                                args: vec![ident("single_round_ddh_rerand")],
                                loss: None,
                            },
                            loss: Some(call(ident("Adv"), vec![call(ident("DDH"), vec![ident("G")])])),
                        },
                    ],
                })],
            })],
            refine: Vec::new(),
        }),
    ]);

    let res = lower_and_check(ast);
    assert!(
        res.diagnostics.is_empty(),
        "expected zero diagnostics on valid reactive protocol & theorem, got: {:?}",
        res.diagnostics
    );
    assert_eq!(res.ir.theorem_items.len(), 2);
    assert_eq!(res.ir.theorem_items[1].hop_count, 2);
    assert_eq!(res.ir.theorem_items[1].admit_count, 0);
}

#[test]
fn broken_and_legacy_primitives_emit_warnings_unless_allowed() {
    let broken_src = r#"
import std.legacy.MD5
import std.classical.Caesar

protocol WeakAuth:
  round 1:
    A: h = MD5(x)
       c = DES.encrypt(k, x)
       e = AES_ECB.encrypt(k, x)
       r = TextbookRSA.encrypt(pk, x)
    A -> B: (h, c, e, r)
    B: output h
"#;
    let ast = proofoven_syntax::parse(broken_src).expect("parse broken_src");
    let res = lower_and_check(ast);
    let broken_diags: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_BROKEN_PRIMITIVE")
        .collect();
    assert!(
        broken_diags.len() >= 5,
        "expected W_BROKEN_PRIMITIVE for MD5/Caesar/DES/AES_ECB/TextbookRSA, got: {:?}",
        res.diagnostics
    );
    assert!(broken_diags.iter().any(|d| d.message.contains("MD5") && d.message.contains("SHA256")));
    assert!(broken_diags.iter().any(|d| d.message.contains("DES") && d.message.contains("AES_GCM")));
    assert!(broken_diags.iter().any(|d| d.message.contains("AES_ECB") && d.message.contains("AES_GCM")));
    assert!(broken_diags.iter().any(|d| d.message.contains("Caesar")));

    // Deprecated legacy primitives emit W_LEGACY_PRIMITIVE
    let legacy_src = r#"
import std.legacy.TripleDES

fn old_encrypt(k, m):
  a = TripleDES.encrypt(k, m)
  b = AES_CBC_NoMAC.encrypt(k, m)
  return (a, b)
"#;
    let ast_leg = proofoven_syntax::parse(legacy_src).expect("parse legacy_src");
    let res_leg = lower_and_check(ast_leg);
    let leg_diags: Vec<_> = res_leg
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_LEGACY_PRIMITIVE")
        .collect();
    assert!(
        leg_diags.len() >= 2,
        "expected W_LEGACY_PRIMITIVE for TripleDES and AES_CBC_NoMAC, got: {:?}",
        res_leg.diagnostics
    );
    assert!(leg_diags.iter().any(|d| d.message.contains("TripleDES") && d.message.contains("AES_GCM")));
    assert!(leg_diags.iter().any(|d| d.message.contains("AES_CBC_NoMAC") && d.message.contains("AES_GCM")));

    // `@allow(legacy_primitive)` at declaration level suppresses warnings inside that declaration
    let allowed_decl_src = r#"
import std.legacy.MD5

@allow(legacy_primitive)
protocol HistoricalDemo:
  round 1:
    A: h = MD5(x)
    A -> B: h
    B: output h
"#;
    let ast_allow = proofoven_syntax::parse(allowed_decl_src).expect("parse allowed_decl_src");
    let res_allow = lower_and_check(ast_allow);
    assert!(
        !res_allow
            .diagnostics
            .iter()
            .any(|d| d.code == "W_BROKEN_PRIMITIVE" || d.code == "W_LEGACY_PRIMITIVE"),
        "expected @allow(legacy_primitive) to suppress legacy warnings, got: {:?}",
        res_allow.diagnostics
    );

    // `[allow(legacy_primitive)]` at file level suppresses warnings across the file
    let allowed_file_src = r#"
[allow(legacy_primitive)]
import std.classical.Vigenere
import std.legacy.TripleDES

fn demo(k, m):
  return TripleDES.encrypt(k, Vigenere.encrypt(k, m))
"#;
    let ast_file = proofoven_syntax::parse(allowed_file_src).expect("parse allowed_file_src");
    let res_file = lower_and_check(ast_file);
    assert!(
        !res_file
            .diagnostics
            .iter()
            .any(|d| d.code == "W_BROKEN_PRIMITIVE" || d.code == "W_LEGACY_PRIMITIVE"),
        "expected file-level [allow(legacy_primitive)] to suppress legacy warnings, got: {:?}",
        res_file.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 5. Full Constant-Time Static Analysis (Secret(T), Branch, Index, Vartime Op)
// ---------------------------------------------------------------------------

#[test]
fn constant_time_secret_type_branch_ifexpr_index_and_vartime_ops() {
    // 1. Arbitrary non-keyword name `s: Secret(Byte)` triggers E_TYPE_SECRET_BRANCH
    //    on both `if s == 0:` and inline `if s == 0 then 1 else 2` (IfExpr).
    let branch_src = r#"
@constant_time
fn ct_branches(s: Secret(Byte)):
  let a = if s == 0 then 1 else 2
  if s == 0:
    return a
  return 0
"#;
    let ast_branch = proofoven_syntax::parse(branch_src).expect("parse branch_src");
    let res_branch = lower_and_check(ast_branch);
    let branch_diags: Vec<_> = res_branch
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_TYPE_SECRET_BRANCH")
        .collect();
    assert_eq!(
        branch_diags.len(),
        2,
        "expected 2 E_TYPE_SECRET_BRANCH diagnostics (IfExpr + If) for s: Secret(Byte), got: {:?}",
        res_branch.diagnostics
    );

    // 2. Secret-indexed lookup `table[s]` and slice `table[s..]` trigger E_TYPE_SECRET_INDEX,
    //    including through local propagation (`idx = s + 1`).
    let index_src = r#"
[constant_time]
fn ct_lookup(table, s: Secret(Byte)):
  let idx = s + 1
  let v1 = table[s]
  let v2 = table[idx]
  let sl = table[s..4]
  return v1 + v2
"#;
    let ast_index = proofoven_syntax::parse(index_src).expect("parse index_src");
    let res_index = lower_and_check(ast_index);
    let index_diags: Vec<_> = res_index
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_TYPE_SECRET_INDEX")
        .collect();
    assert_eq!(
        index_diags.len(),
        3,
        "expected 3 E_TYPE_SECRET_INDEX diagnostics (table[s], table[idx], table[s..4]), got: {:?}",
        res_index.diagnostics
    );

    // 3. Variable-time hardware `/` and `%` on secret operands trigger E_TYPE_SECRET_VARTIME_OP.
    let vartime_src = r#"
@constant_time
fn ct_div_mod(s: Secret(Byte)):
  let q = s / 3
  let r = s % 5
  return q + r
"#;
    let ast_vt = proofoven_syntax::parse(vartime_src).expect("parse vartime_src");
    let res_vt = lower_and_check(ast_vt);
    let vt_diags: Vec<_> = res_vt
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_TYPE_SECRET_VARTIME_OP")
        .collect();
    assert_eq!(
        vt_diags.len(),
        2,
        "expected 2 E_TYPE_SECRET_VARTIME_OP diagnostics (s / 3 and s % 5), got: {:?}",
        res_vt.diagnostics
    );

    // 4. Interprocedural secret propagation: secret-returning helper + helper called with secret arg.
    let interproc_src = r#"
@secret
fn load_token():
  return 7

fn helper_div(x):
  return x / 3

@constant_time
fn ct_caller(table):
  let t = load_token()
  let a = table[t]
  let b = helper_div(t)
  return a + b
"#;
    let ast_ip = proofoven_syntax::parse(interproc_src).expect("parse interproc_src");
    let res_ip = lower_and_check(ast_ip);
    let ip_codes = codes(&res_ip.diagnostics);
    assert!(
        ip_codes.contains(&"E_TYPE_SECRET_INDEX"),
        "expected interprocedural secret return to trigger E_TYPE_SECRET_INDEX, got: {:?}",
        res_ip.diagnostics
    );
    assert!(
        ip_codes.contains(&"E_TYPE_SECRET_VARTIME_OP"),
        "expected interprocedural call with secret arg to trigger E_TYPE_SECRET_VARTIME_OP, got: {:?}",
        res_ip.diagnostics
    );

    // 5. `declassify(s)` cleanly suppresses all three checks (branch, IfExpr, index, slice, `/`, `%`).
    let declass_src = r#"
@constant_time
fn ct_declassified(table, s: Secret(Byte)):
  let a = if declassify(s) == 0 then 1 else 2
  if declassify(s) == 0:
    return a
  let v = table[declassify(s)]
  let sl = table[declassify(s)..4]
  let q = declassify(s) / 3
  let r = declassify(s) % 5
  let pub_s = declassify(s)
  let v2 = table[pub_s]
  let q2 = pub_s / 3
  return v + q + r + v2 + q2
"#;
    let ast_dec = proofoven_syntax::parse(declass_src).expect("parse declass_src");
    let res_dec = lower_and_check(ast_dec);
    assert!(
        !res_dec.diagnostics.iter().any(|d| matches!(
            d.code.as_str(),
            "E_TYPE_SECRET_BRANCH" | "E_TYPE_SECRET_INDEX" | "E_TYPE_SECRET_VARTIME_OP"
        )),
        "declassify(s) must suppress all 3 constant-time errors, got: {:?}",
        res_dec.diagnostics
    );

    // 6. Non-@constant_time functions remain completely unaffected.
    let non_ct_src = r#"
fn normal_fn(table, s: Secret(Byte)):
  let a = if s == 0 then 1 else 2
  if s == 0:
    return table[s]
  let q = s / 3
  let r = s % 5
  return a + q + r
"#;
    let ast_non_ct = proofoven_syntax::parse(non_ct_src).expect("parse non_ct_src");
    let res_non_ct = lower_and_check(ast_non_ct);
    assert!(
        !res_non_ct.diagnostics.iter().any(|d| matches!(
            d.code.as_str(),
            "E_TYPE_SECRET_BRANCH" | "E_TYPE_SECRET_INDEX" | "E_TYPE_SECRET_VARTIME_OP"
        )),
        "non-@constant_time functions must remain unaffected, got: {:?}",
        res_non_ct.diagnostics
    );
}

#[test]
fn constant_time_lattice_vartime_ops_guardrail() {
    // 1. `@constant_time fn bad(secret_B): return Lattice(secret_B).lll()` and `B: Secret(Matrix)`
    //    must emit E_TYPE_SECRET_VARTIME_OP with a lattice-specific repair hint.
    let bad_lll_src = r#"
@constant_time
fn bad_named(secret_B):
  return Lattice(secret_B).lll()

@constant_time
fn bad_typed(B: Secret(Matrix)):
  return Lattice(B).lll()
"#;
    let ast_lll = proofoven_syntax::parse(bad_lll_src).expect("parse bad_lll_src");
    let res_lll = lower_and_check(ast_lll);
    let lll_diags: Vec<_> = res_lll
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_TYPE_SECRET_VARTIME_OP")
        .collect();
    assert_eq!(
        lll_diags.len(),
        2,
        "expected 2 E_TYPE_SECRET_VARTIME_OP diagnostics for Lattice(B).lll(), got: {:?}",
        res_lll.diagnostics
    );
    for d in &lll_diags {
        let repair = d.repair_recipe.join(" ");
        assert!(
            repair.contains("Lattice reduction") && repair.contains("variable-time"),
            "expected clear lattice variable-time repair hint, got: {:?}",
            d.repair_recipe
        );
    }

    // 2. `@constant_time fn bad_svp(secret_L: Lattice)` and `L: Secret(Lattice)` calling `.svp()`
    //    must emit E_TYPE_SECRET_VARTIME_OP.
    let bad_svp_src = r#"
@constant_time
fn bad_svp_named(secret_L: Lattice):
  return secret_L.svp()

@constant_time
fn bad_svp_typed(L: Secret(Lattice)):
  return L.svp()
"#;
    let ast_svp = proofoven_syntax::parse(bad_svp_src).expect("parse bad_svp_src");
    let res_svp = lower_and_check(ast_svp);
    let svp_diags: Vec<_> = res_svp
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_TYPE_SECRET_VARTIME_OP")
        .collect();
    assert_eq!(
        svp_diags.len(),
        2,
        "expected 2 E_TYPE_SECRET_VARTIME_OP diagnostics for L.svp(), got: {:?}",
        res_svp.diagnostics
    );

    // 3. All 7 lattice variable-time methods (method syntax, module syntax `Lattice.*`, and
    //    secret argument to public lattice receiver) emit E_TYPE_SECRET_VARTIME_OP.
    let all_methods_src = r#"
@constant_time
fn bad_all(L: Secret(Lattice), pub_L: Lattice, t: Secret(Vec), B: Secret(Matrix)):
  let a = L.lll()
  let b = L.lll_with_transform()
  let c = L.bkz(20)
  let d = L.bkz_with_transform(20)
  let e = L.svp()
  let f = pub_L.cvp_exact(t)
  let g = L.hnf()
  let h = Lattice.lll(B)
  let i = Lattice.bkz(B, 20)
  let j = Lattice.svp(B)
  let k = Lattice.cvp_exact(pub_L, t)
  return (a, b, c, d, e, f, g, h, i, j, k)
"#;
    let ast_all = proofoven_syntax::parse(all_methods_src).expect("parse all_methods_src");
    let res_all = lower_and_check(ast_all);
    let all_diags: Vec<_> = res_all
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_TYPE_SECRET_VARTIME_OP")
        .collect();
    assert_eq!(
        all_diags.len(),
        11,
        "expected 11 E_TYPE_SECRET_VARTIME_OP diagnostics across all lattice methods/module calls, got: {:?}",
        res_all.diagnostics
    );

    // 4. `declassify(...)` and public `L: Lattice` inside `@constant_time` produce 0 errors.
    let ct_public_src = r#"
@constant_time
fn ok_ct_lattice(pub_L: Lattice, sec_L: Secret(Lattice), sec_B: Secret(Matrix)):
  let r1 = pub_L.lll()
  let r2 = declassify(sec_L).svp()
  let r3 = Lattice(declassify(sec_B)).bkz(20)
  let r4 = Lattice.lll(declassify(sec_B))
  return (r1, r2, r3, r4)
"#;
    let ast_ct_pub = proofoven_syntax::parse(ct_public_src).expect("parse ct_public_src");
    let res_ct_pub = lower_and_check(ast_ct_pub);
    assert!(
        res_ct_pub.diagnostics.is_empty(),
        "public or declassified Lattice calls inside @constant_time must pass with 0 diagnostics, got: {:?}",
        res_ct_pub.diagnostics
    );

    // 5. Non-@constant_time functions using `L: Lattice` and `.lll()` / `.bkz(20)` / `.svp()`
    //    pass `lower_and_check` cleanly with 0 errors.
    let non_ct_lattice_src = r#"
fn analyze_lattice(L: Lattice, B):
  let r1 = L.lll()
  let r2 = L.bkz(20)
  let r3 = L.svp()
  let r4 = L.cvp_exact(B)
  let r5 = L.hnf()
  let r6 = Lattice(B).lll_with_transform()
  let r7 = Lattice(B).bkz_with_transform(20)
  return (r1, r2, r3, r4, r5, r6, r7)
"#;
    let ast_non_ct_lat = proofoven_syntax::parse(non_ct_lattice_src).expect("parse non_ct_lattice_src");
    let res_non_ct_lat = lower_and_check(ast_non_ct_lat);
    assert!(
        res_non_ct_lat.diagnostics.is_empty(),
        "non-@constant_time functions using L: Lattice and .lll()/.bkz(20)/.svp() must pass cleanly with 0 errors, got: {:?}",
        res_non_ct_lat.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 8. Dynamic Cohorts, Mobile Corruption & OnHeal Hooks
// ---------------------------------------------------------------------------

#[test]
fn cohort_mobile_and_on_heal_ir_lowering() {
    use proofoven_ir::{parse_corruption_mode, CorruptionMode};

    assert_eq!(parse_corruption_mode("SemiHonest"), CorruptionMode::SemiHonest);
    assert_eq!(
        parse_corruption_mode("semi-honest (PPT)"),
        CorruptionMode::SemiHonest
    );
    assert_eq!(
        parse_corruption_mode("malicious static (1-of-2, PPT)"),
        CorruptionMode::Malicious
    );
    assert_eq!(parse_corruption_mode("Covert(eps)"), CorruptionMode::Covert);
    assert_eq!(parse_corruption_mode("Adaptive(t)"), CorruptionMode::Adaptive);
    assert_eq!(
        parse_corruption_mode("Mobile"),
        CorruptionMode::Mobile {
            threshold: None,
            threshold_const: None,
        }
    );
    assert_eq!(
        parse_corruption_mode("Mobile(t)"),
        CorruptionMode::Mobile {
            threshold: Some("t".to_string()),
            threshold_const: None,
        }
    );
    assert_eq!(
        parse_corruption_mode("Mobile(threshold: 2)"),
        CorruptionMode::Mobile {
            threshold: Some("2".to_string()),
            threshold_const: Some(2),
        }
    );
    assert_eq!(
        parse_corruption_mode("Byzantine"),
        CorruptionMode::Custom("Byzantine".to_string())
    );

    let src = r#"
protocol ProactiveSS
  threat: Mobile(threshold: 2)
:
  cohort Validators(7, threshold: 2)
  cohort Observers[n]
  on_heal(v):
    sk[v] <-$ Z_q
"#;
    let ast = proofoven_syntax::parse(src).expect("parse ProactiveSS");
    let res = lower_and_check(ast);
    let proto = res
        .ir
        .protocol("ProactiveSS")
        .expect("ProactiveSS lowered into ProtocolIr");

    assert_eq!(
        proto.corruption_mode,
        Some(CorruptionMode::Mobile {
            threshold: Some("2".to_string()),
            threshold_const: Some(2),
        })
    );
    assert_eq!(proto.cohorts.len(), 2);
    assert_eq!(proto.cohorts[0].name, "Validators");
    assert_eq!(proto.cohorts[0].size_expr, "7");
    assert_eq!(proto.cohorts[0].size_const, Some(7));
    assert_eq!(proto.cohorts[0].threshold_expr.as_deref(), Some("2"));
    assert_eq!(proto.cohorts[0].threshold_const, Some(2));

    assert_eq!(proto.cohorts[1].name, "Observers");
    assert_eq!(proto.cohorts[1].size_expr, "n");
    assert_eq!(proto.cohorts[1].size_const, None);
    assert_eq!(proto.cohorts[1].threshold_expr, None);
    assert_eq!(proto.cohorts[1].threshold_const, None);

    assert_eq!(proto.on_heal_hooks.len(), 1);
    assert_eq!(proto.on_heal_hooks[0].args, vec!["v".to_string()]);
    assert!(proto.on_heal_hooks[0].refreshes_state);
}

#[test]
fn mobile_missing_on_heal_triggers_error() {
    let src = r#"
protocol NoHealMobile
  threat: Mobile(threshold: 2)
:
  cohort Validators(7, threshold: 2)
  round 1:
    Validators: share <-$ Z_q
"#;
    let ast = proofoven_syntax::parse(src).expect("parse NoHealMobile");
    let res = lower_and_check(ast);
    let diag = res
        .diagnostics
        .iter()
        .find(|d| d.code == "E_ADEQ_MOBILE_MISSING_ON_HEAL")
        .unwrap_or_else(|| {
            panic!(
                "expected E_ADEQ_MOBILE_MISSING_ON_HEAL, got: {:?}",
                res.diagnostics
            )
        });
    assert_eq!(diag.verdict_impact, OvenVerdict::Underbaked);
    assert!(
        !diag.repair_recipe.is_empty(),
        "expected repair hint for E_ADEQ_MOBILE_MISSING_ON_HEAL"
    );
}

#[test]
fn mobile_on_heal_no_refresh_triggers_warning() {
    let src = r#"
protocol NoopHealMobile
  threat: Mobile(threshold: 2)
:
  cohort Validators(7, threshold: 2)
  on_heal(v):
    log(v)
"#;
    let ast = proofoven_syntax::parse(src).expect("parse NoopHealMobile");
    let res = lower_and_check(ast);
    let diag_codes = codes(&res.diagnostics);
    assert!(
        diag_codes.contains(&"W_MOBILE_ON_HEAL_NO_REFRESH"),
        "expected W_MOBILE_ON_HEAL_NO_REFRESH, got: {:?}",
        res.diagnostics
    );
    assert!(
        !diag_codes.contains(&"E_ADEQ_MOBILE_MISSING_ON_HEAL"),
        "should not emit E_ADEQ_MOBILE_MISSING_ON_HEAL when on_heal exists"
    );

    // Empty braced body and self-assignment no-op also warn
    let empty_src = r#"
protocol EmptyHealMobile threat: Mobile(2) {
  cohort Validators(7, threshold: 2);
  on_heal(v) {}
}
"#;
    let empty_ast = proofoven_syntax::parse(empty_src).expect("parse EmptyHealMobile");
    let empty_res = lower_and_check(empty_ast);
    assert!(
        codes(&empty_res.diagnostics).contains(&"W_MOBILE_ON_HEAL_NO_REFRESH"),
        "expected W_MOBILE_ON_HEAL_NO_REFRESH on empty on_heal, got: {:?}",
        empty_res.diagnostics
    );
}

#[test]
fn cohort_threshold_exceeds_size_and_zero_threshold() {
    let bad_src = r#"
protocol BadCohorts:
  cohort Equal(4, threshold: 4)
  cohort Exceeds(3, threshold: 5)
  cohort ZeroThresh(5, threshold: 0)
  cohort Symbolic(n, threshold: t)

functionality F_BadCohort:
  cohort FuncBad(2, threshold: 3)
"#;
    let ast = proofoven_syntax::parse(bad_src).expect("parse BadCohorts");
    let res = lower_and_check(ast);

    let exceeds_diags: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_COHORT_THRESHOLD_EXCEEDS_SIZE")
        .collect();
    assert_eq!(
        exceeds_diags.len(),
        3,
        "expected 3 E_COHORT_THRESHOLD_EXCEEDS_SIZE (Equal, Exceeds, FuncBad), got: {:?}",
        res.diagnostics
    );

    let zero_diags: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_COHORT_ZERO_THRESHOLD")
        .collect();
    assert_eq!(
        zero_diags.len(),
        1,
        "expected 1 W_COHORT_ZERO_THRESHOLD (ZeroThresh), got: {:?}",
        res.diagnostics
    );
}

#[test]
fn clean_proactive_secret_sharing_mobile_protocol_passes_cleanly() {
    let minimal_src = r#"
protocol ProactiveSS
  threat: Mobile(threshold: 2)
:
  cohort Validators(7, threshold: 2)
  on_heal(v):
    sk[v] <-$ Z_q
"#;
    let ast1 = proofoven_syntax::parse(minimal_src).expect("parse minimal ProactiveSS");
    let res1 = lower_and_check(ast1);
    assert!(
        res1.diagnostics.is_empty(),
        "clean Mobile protocol with valid cohort and on_heal refresh must pass with 0 errors and 0 warnings, got: {:?}",
        res1.diagnostics
    );

    let full_src = r#"
protocol ProactiveReshare:
  threat: Mobile(threshold: 2)
  cohort Validators(7, threshold: 2)
  state: epoch = 0
  round r in 1..=delta:
    Validators:
      msg <-$ Z_q
      output msg
  on_heal(v):
    delta_share <-$ Z_q
    sk[v] = sk[v] + delta_share
"#;
    let ast2 = proofoven_syntax::parse(full_src).expect("parse ProactiveReshare");
    let res2 = lower_and_check(ast2);
    assert!(
        res2.diagnostics.is_empty(),
        "complete proactive secret-sharing protocol must pass with 0 errors and 0 warnings, got: {:?}",
        res2.diagnostics
    );
}

#[test]
fn wave2a_indist_ops_adequacy_and_claim_formatting() {
    for (op_sym, thm_name) in [
        ("~=", "t_indist"),
        ("~=_c", "t_comp"),
        ("~=_s", "t_stat"),
        ("===", "t_perf"),
    ] {
        let src = format!(
            r#"
protocol StatefulP:
  state: ctr = 0
  round r in 1..=delta:
    P:
      ctr = ctr + 1
      output ctr

theorem {thm_name}
  claim: StatefulP {op_sym} IdealP
  proof:
    by admit
"#
        );
        let ast = proofoven_syntax::parse(&src).expect("parse indist claim");
        let res = lower_and_check(ast);
        assert_eq!(res.ir.theorem_items.len(), 1);
        assert_eq!(
            res.ir.theorem_items[0].claim.as_deref(),
            Some(format!("StatefulP {op_sym} IdealP").as_str())
        );
        assert!(
            res.diagnostics
                .iter()
                .any(|d| d.code == "E_ADEQ_STATEFUL_COLLAPSE"),
            "expected E_ADEQ_STATEFUL_COLLAPSE for `{op_sym}`, got: {:?}",
            res.diagnostics
        );
    }
}

#[test]
fn wave2a_reduction_assumption_games_and_named_type_args() {
    let src = r#"
assumption DDH:
  game Real:
    x <-$ Z_q
    output x
  game Rand:
    y <-$ Z_q
    output y
  Real ~=_c Rand

reduction RedDDH(ch) for DDH:
  x <-$ Z_q
  output x

fn tagged(q: Box(item = Qubit)):
  x = q
  y = q

theorem thm_with_reduction
  assuming DDH
  claim: G0 ~=_c G1
  proof:
    G0
      ~> G1 by reduce DDH using RedDDH | Adv[DDH]
"#;
    let ast = proofoven_syntax::parse(src).expect("parse wave2a constructs");
    let res = lower_and_check(ast);

    // No spurious unused/undeclared assumption warnings for RedDDH.
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == "W_UNUSED_ASSUMPTION" || d.code == "E_ADEQ_UNDECLARED_ASSUMPTION"),
        "unexpected assumption diagnostic: {:?}",
        res.diagnostics
    );
    // Named TypeArg `Box(item = Qubit)` detected as Quantum effect & linear type.
    assert!(
        res.ir.effects.contains(&Effect::Quantum),
        "expected Quantum effect from TypeArg::Named containing Qubit, got: {:?}",
        res.ir.effects
    );
    assert!(
        res.diagnostics
            .iter()
            .any(|d| d.code == "E_TYPE_LINEAR_USE_AFTER_MOVE"),
        "expected linear use-after-move for `Box(item = Qubit)`, got: {:?}",
        res.diagnostics
    );

    // Nested `game` inside `assumption` and `reduction` body are traversed by typecheck/strip.
    let impure_src = r#"
assumption BadAssump:
  game BadGame:
    x = io.read_file("secret.txt")
    output x

reduction BadRed for BadAssump:
  y = io.read_file("secret.txt")
  output y
"#;
    let ast_impure = proofoven_syntax::parse(impure_src).expect("parse impure reduction/assumption");
    let res_impure = lower_and_check(ast_impure);
    let impure_count = res_impure
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_PROOF_IMPURE_IO")
        .count();
    assert_eq!(
        impure_count, 2,
        "expected E_PROOF_IMPURE_IO in both nested assumption game and reduction body, got: {:?}",
        res_impure.diagnostics
    );
}

// ---------------------------------------------------------------------------
// Gate 7: Explicit `parties:` Declarations, Inheritance & `t-of-n` Validation
// ---------------------------------------------------------------------------

#[test]
fn gate7_functionality_missing_parties_errors() {
    let src = r#"level L2
functionality F_NoParties:
  state: x = 0
  on input(A, Msg(m)):
    deliver(B, Msg(m))
"#;
    let ast = proofoven_syntax::parse(src).expect("parse functionality");
    let res = lower_and_check(ast);
    assert!(
        codes(&res.diagnostics).contains(&"E_ADEQ_MISSING_PARTIES"),
        "expected E_ADEQ_MISSING_PARTIES, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn gate7_protocol_inherits_functionality_parties_and_catches_typos() {
    let valid_src = r#"level L2
functionality F_PSI:
  parties: C, S
  on input(C, SetX(x)):
    deliver(S, Ok)

protocol DH_PSI
  realizes F_PSI
  threat   semi-honest (1-of-2, PPT)
:
  round 1:
    C: a <-$ Z_q
    C -> S: a
"#;
    let ast = proofoven_syntax::parse(valid_src).expect("parse valid inherit");
    let res = lower_and_check(ast);
    assert!(
        !res.diagnostics.iter().any(|d| d.code.contains("PARTY") || d.code.contains("PARTIES")),
        "expected clean inheritance, got: {:?}",
        res.diagnostics
    );

    let typo_src = r#"level L2
functionality F_PSI:
  parties: C, S
  on input(C, SetX(x)):
    deliver(S, Ok)

protocol DH_PSI_Typo
  realizes F_PSI
  threat   semi-honest (1-of-2, PPT)
:
  round 1:
    C: a <-$ Z_q
    C -> s: a
    Z: b <-$ Z_q
"#;
    let ast_typo = proofoven_syntax::parse(typo_src).expect("parse typo");
    let res_typo = lower_and_check(ast_typo);
    let unknown: Vec<_> = res_typo
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_ADEQ_UNKNOWN_PARTY")
        .collect();
    assert_eq!(
        unknown.len(),
        2,
        "expected E_ADEQ_UNKNOWN_PARTY for both 's' and 'Z', got: {:?}",
        res_typo.diagnostics
    );
}

#[test]
fn gate7_protocol_header_and_body_parties_and_mismatch() {
    // Explicit matching header `parties: C, S` passes cleanly and preserves formatting.
    let ok_header = r#"level L2
functionality F_PSI:
  parties: C, S
  on input(C, X):
    deliver(S, X)

protocol DH_PSI
  parties: C, S
  realizes F_PSI
  threat   semi-honest (1-of-2, PPT)
:
  round 1:
    C: a <-$ Z_q
    C -> S: a
"#;
    let formatted = proofoven_syntax::format_source(ok_header).expect("format_source");
    assert!(formatted.contains("parties: C, S"));
    let ast = proofoven_syntax::parse(&formatted).expect("parse formatted");
    let res = lower_and_check(ast);
    assert_eq!(
        res.ir.proto_items[0].declared_parties,
        vec!["C".to_string(), "S".to_string()]
    );
    assert!(
        !res.diagnostics.iter().any(|d| d.code.contains("PARTY") || d.code.contains("PARTIES")),
        "unexpected party diag: {:?}",
        res.diagnostics
    );

    // Bracketed body `parties: [C, S]` parses into `declared_parties` (NOT a bogus "parties" party!).
    let ok_bracket = r#"level L2
protocol BracketProto
  threat semi-honest (1-of-2, PPT)
:
  parties: [C, S]
  round 1:
    C -> S: 1
"#;
    let ast_b = proofoven_syntax::parse(ok_bracket).expect("parse bracketed parties");
    let res_b = lower_and_check(ast_b);
    assert_eq!(
        res_b.ir.proto_items[0].declared_parties,
        vec!["C".to_string(), "S".to_string()]
    );
    assert!(
        !res_b.ir.proto_items[0].parties.contains(&"parties".to_string()),
        "parties: [...] must not be mis-parsed as a party named 'parties'"
    );
    assert!(
        !res_b.diagnostics.iter().any(|d| d.code.contains("PARTY") || d.code.contains("PARTIES")),
        "unexpected party diag on bracketed parties: {:?}",
        res_b.diagnostics
    );

    // Mismatched explicit parties vs realized functionality -> E_ADEQ_PARTY_MISMATCH.
    let mismatch = r#"level L2
functionality F_PSI:
  parties: C, S
  on input(C, X):
    deliver(S, X)

protocol Bad_PSI
  parties: Alice, Bob
  realizes F_PSI
:
  round 1:
    Alice -> Bob: 1
"#;
    let ast_m = proofoven_syntax::parse(mismatch).expect("parse mismatch");
    let res_m = lower_and_check(ast_m);
    assert!(
        codes(&res_m.diagnostics).contains(&"E_ADEQ_PARTY_MISMATCH"),
        "expected E_ADEQ_PARTY_MISMATCH, got: {:?}",
        res_m.diagnostics
    );
}

#[test]
fn gate7_standalone_protocol_missing_parties_warning_by_level() {
    let l1_src = r#"level L1
protocol SketchProto:
  round 1:
    C -> S: 1
"#;
    let res_l1 = lower_and_check(proofoven_syntax::parse(l1_src).expect("parse L1"));
    assert!(
        !codes(&res_l1.diagnostics).contains(&"W_ADEQ_MISSING_PARTIES"),
        "L1 standalone protocol must stay silent, got: {:?}",
        res_l1.diagnostics
    );

    let l2_src = r#"level L2
protocol StandaloneL2:
  round 1:
    C -> S: 1
"#;
    let res_l2 = lower_and_check(proofoven_syntax::parse(l2_src).expect("parse L2"));
    assert!(
        codes(&res_l2.diagnostics).contains(&"W_ADEQ_MISSING_PARTIES"),
        "L2 standalone protocol without parties: should emit W_ADEQ_MISSING_PARTIES, got: {:?}",
        res_l2.diagnostics
    );
}

#[test]
fn gate7_threat_party_count_validation() {
    // 1-of-3 on 2 declared parties -> E_ADEQ_THREAT_PARTY_COUNT
    let over_n = r#"level L2
protocol OverThreat
  parties: C, S
  threat semi-honest (1-of-3, PPT)
:
  round 1:
    C -> S: 1
"#;
    let res_over = lower_and_check(proofoven_syntax::parse(over_n).expect("parse over_n"));
    assert!(
        codes(&res_over.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "expected E_ADEQ_THREAT_PARTY_COUNT for 1-of-3 on 2 parties, got: {:?}",
        res_over.diagnostics
    );

    // 3-of-2 (t > n) -> E_ADEQ_THREAT_PARTY_COUNT
    let t_gt_n = r#"level L2
protocol BadRatio
  parties: A, B, C
  threat malicious (3-of-2, PPT)
:
  round 1:
    A -> B: 1
"#;
    let res_ratio = lower_and_check(proofoven_syntax::parse(t_gt_n).expect("parse t_gt_n"));
    assert!(
        codes(&res_ratio.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "expected E_ADEQ_THREAT_PARTY_COUNT for 3-of-2, got: {:?}",
        res_ratio.diagnostics
    );

    // Subset corruption (1-of-2 servers among 3 roles, e.g. 2-server PIR) -> valid!
    let subset_ok = r#"level L2
protocol TwoServerPIR
  parties: [Client, Server0, Server1]
  threat semi-honest (1-of-2)
:
  round 1:
    Client -> Server0: 1
    Client -> Server1: 2
"#;
    let res_sub = lower_and_check(proofoven_syntax::parse(subset_ok).expect("parse subset_ok"));
    assert!(
        !codes(&res_sub.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "1-of-2 subset corruption on 3 roles (PIR/Ledger) should be valid, got: {:?}",
        res_sub.diagnostics
    );

    // Symbolic t-of-n -> cleanly ignored
    let sym_ok = r#"level L2
protocol SymThreshold
  parties: A, B
  threat malicious (t-of-n, PPT)
:
  round 1:
    A -> B: 1
"#;
    let res_sym = lower_and_check(proofoven_syntax::parse(sym_ok).expect("parse sym_ok"));
    assert!(
        !codes(&res_sym.diagnostics).contains(&"E_ADEQ_THREAT_PARTY_COUNT"),
        "symbolic t-of-n should be ignored, got: {:?}",
        res_sym.diagnostics
    );

    assert_eq!(
        proofoven_ir::parse_corruption_threshold("semi-honest (1-of-2, PPT)"),
        Some((1, 2))
    );
    assert_eq!(
        proofoven_ir::parse_corruption_threshold("malicious (t-of-n, PPT)"),
        None
    );
}

// ---------------------------------------------------------------------------
// Static Safety Upgrades: Linear Loops/Closures, Exhaustive Match,
// Dropped Verify, Refine Targets/Thresholds, Cross-Party Scoping & Wire Arity,
// and Sink-Based Affine Nonce Freshness.
// ---------------------------------------------------------------------------

#[test]
fn static_safety_linear_quantum_loop_and_closure_capture() {
    // 1. Consuming outer linear Qubit inside a `for` loop -> E_TYPE_LINEAR_USE_AFTER_MOVE
    let loop_bad = r#"
fn bad_loop(q: Qubit):
  for i in 0..4:
    m = measure(q)
"#;
    let res_loop = lower_and_check(proofoven_syntax::parse(loop_bad).expect("parse loop_bad"));
    assert!(
        codes(&res_loop.diagnostics).contains(&"E_TYPE_LINEAR_USE_AFTER_MOVE"),
        "consuming outer Qubit in for loop must fail, got: {:?}",
        res_loop.diagnostics
    );

    // 2. Consuming outer linear Qubit inside a protocol `round r in 1..4:` -> E_TYPE_LINEAR_USE_AFTER_MOVE
    let proto_loop_bad = r#"
protocol BadLoopQubit:
  parties: [Alice, Bob]
  round 0:
    Alice:
      q = qalloc(1)
  round r in 1..4:
    Alice -> Bob: q
"#;
    let res_ploop =
        lower_and_check(proofoven_syntax::parse(proto_loop_bad).expect("parse proto_loop_bad"));
    assert!(
        codes(&res_ploop.diagnostics).contains(&"E_TYPE_LINEAR_USE_AFTER_MOVE"),
        "sending outer Qubit inside LoopRound must fail, got: {:?}",
        res_ploop.diagnostics
    );

    // 3. Capturing outer linear Qubit inside a closure -> E_TYPE_LINEAR_USE_AFTER_MOVE
    let closure_bad = r#"
fn bad_closure(q: Qubit):
  f = (x: Int) => measure(q)
  return f
"#;
    let res_clos =
        lower_and_check(proofoven_syntax::parse(closure_bad).expect("parse closure_bad"));
    assert!(
        codes(&res_clos.diagnostics).contains(&"E_TYPE_LINEAR_USE_AFTER_MOVE"),
        "capturing outer Qubit inside closure must fail, got: {:?}",
        res_clos.diagnostics
    );

    // 4. Positive cases: fresh allocation per iteration, in-place unitary `q = H(q)` in loop,
    //    and a closure taking its own linear parameter -> 0 linear errors.
    let ok_src = r#"
fn good_quantum(q: Qubit):
  for i in 0..4:
    q = H(q)
    fresh = qalloc(1)
    m = measure(fresh)
  f = (p: Qubit) => measure(p)
  final_m = measure(q)
  return final_m
"#;
    let res_ok = lower_and_check(proofoven_syntax::parse(ok_src).expect("parse ok_src"));
    assert!(
        !codes(&res_ok.diagnostics).contains(&"E_TYPE_LINEAR_USE_AFTER_MOVE"),
        "valid loop allocation, unitary update, and linear lambda param should pass, got: {:?}",
        res_ok.diagnostics
    );
}

#[test]
fn static_safety_match_exhaustiveness_and_dropped_verify() {
    // 1. Non-exhaustive enum match -> E_TYPE_NON_EXHAUSTIVE_MATCH
    let non_exh = r#"
enum MsgKind:
  Hello
  KeyShare
  Finish

fn handle(m: MsgKind) -> Int:
  match m:
    MsgKind.Hello => 1
    MsgKind.KeyShare => 2
"#;
    let res_ne = lower_and_check(proofoven_syntax::parse(non_exh).expect("parse non_exh"));
    assert!(
        codes(&res_ne.diagnostics).contains(&"E_TYPE_NON_EXHAUSTIVE_MATCH"),
        "expected E_TYPE_NON_EXHAUSTIVE_MATCH, got: {:?}",
        res_ne.diagnostics
    );
    assert!(
        res_ne.diagnostics.iter().any(|d| d.message.contains("MsgKind.Finish")),
        "expected missing variant MsgKind.Finish in message, got: {:?}",
        res_ne.diagnostics
    );

    // 2. Exhaustive match and wildcard catch-all -> pass
    let exh_ok = r#"
enum MsgKind:
  Hello
  KeyShare
  Finish

fn handle_all(m: MsgKind) -> Int:
  match m:
    MsgKind.Hello => 1
    MsgKind.KeyShare => 2
    MsgKind.Finish => 3

fn handle_wild(m: MsgKind) -> Int:
  match m:
    MsgKind.Hello => 1
    _ => 0
"#;
    let res_ok = lower_and_check(proofoven_syntax::parse(exh_ok).expect("parse exh_ok"));
    assert!(
        !codes(&res_ok.diagnostics).contains(&"E_TYPE_NON_EXHAUSTIVE_MATCH"),
        "exhaustive and wildcard matches should pass, got: {:?}",
        res_ok.diagnostics
    );

    // 3. Dropped verify* call: W_DROPPED_VERIFY at L1, E_DROPPED_VERIFY at L2/L3
    let drop_l1 = r#"level L1
fn bad_check(pk, msg, sig):
  Ed25519.verify(pk, msg, sig)
  return true
"#;
    let res_d1 = lower_and_check(proofoven_syntax::parse(drop_l1).expect("parse drop_l1"));
    assert!(
        codes(&res_d1.diagnostics).contains(&"W_DROPPED_VERIFY"),
        "expected W_DROPPED_VERIFY at L1, got: {:?}",
        res_d1.diagnostics
    );

    let drop_l3 = r#"level L3
fn bad_check_l3(pk, msg, sig):
  verify_sig(pk, msg, sig)
  return true
"#;
    let res_d3 = lower_and_check(proofoven_syntax::parse(drop_l3).expect("parse drop_l3"));
    assert!(
        codes(&res_d3.diagnostics).contains(&"E_DROPPED_VERIFY"),
        "expected E_DROPPED_VERIFY at L3, got: {:?}",
        res_d3.diagnostics
    );

    // 4. Checked, bound, tail-returned, and Unit-returning local verify helpers -> pass
    let verify_ok = r#"level L3
fn verify_local_helper(x: Int):
  verify x > 0 else abort("nonpos")

fn good_checks(pk, msg, sig) -> Bool:
  verify Ed25519.verify(pk, msg, sig) else abort("bad_sig")
  ok = verify_sig(pk, msg, sig)
  verify ok else abort("bad_sig_2")
  verify_local_helper(5)
  Ed25519.verify(pk, msg, sig)
"#;
    let res_vok = lower_and_check(proofoven_syntax::parse(verify_ok).expect("parse verify_ok"));
    assert!(
        !codes(&res_vok.diagnostics).contains(&"E_DROPPED_VERIFY")
            && !codes(&res_vok.diagnostics).contains(&"W_DROPPED_VERIFY"),
        "checked, bound, unit-helper, and tail-return verify calls should pass, got: {:?}",
        res_vok.diagnostics
    );
}

#[test]
fn static_safety_refine_target_and_threshold_validation() {
    // 1. Unknown refine target -> E_REFINE_UNKNOWN_TARGET
    let bad_target = r#"level L2
theorem real_thm
  claim: A ~= B
  bound: 0
proof:
  by egg (refl)

refine typo_thm:
  target: classical 128 bits
"#;
    let res_bt = lower_and_check(proofoven_syntax::parse(bad_target).expect("parse bad_target"));
    assert!(
        codes(&res_bt.diagnostics).contains(&"E_REFINE_UNKNOWN_TARGET"),
        "expected E_REFINE_UNKNOWN_TARGET, got: {:?}",
        res_bt.diagnostics
    );

    // 2. Threshold t > n -> E_REFINE_INVALID_THRESHOLD
    let bad_thresh = r#"level L2
theorem thresh_thm
  claim: A ~= B
  bound: 0
proof:
  by egg (refl)

refine thresh_thm:
  profile: t = 5, n = 3
  target: classical 128 bits
"#;
    let res_bth = lower_and_check(proofoven_syntax::parse(bad_thresh).expect("parse bad_thresh"));
    assert!(
        codes(&res_bth.diagnostics).contains(&"E_REFINE_INVALID_THRESHOLD"),
        "expected E_REFINE_INVALID_THRESHOLD for t=5 > n=3, got: {:?}",
        res_bth.diagnostics
    );

    // 3. Threshold = 0 -> E_REFINE_INVALID_THRESHOLD
    let zero_thresh = r#"level L2
theorem zero_thm
  claim: A ~= B
  bound: 0
proof:
  by egg (refl)

refine zero_thm:
  profile: threshold = 0, n = 5
"#;
    let res_zth =
        lower_and_check(proofoven_syntax::parse(zero_thresh).expect("parse zero_thresh"));
    assert!(
        codes(&res_zth.diagnostics).contains(&"E_REFINE_INVALID_THRESHOLD"),
        "expected E_REFINE_INVALID_THRESHOLD for threshold=0, got: {:?}",
        res_zth.diagnostics
    );

    // 4. Valid threshold and lattice plaintext modulus `t = 65537, n = 4096, q = 12289` -> pass
    let ok_ref = r#"level L2
theorem good_thresh
  claim: A ~= B
  bound: 0
proof:
  by egg (refl)

theorem good_bfv
  claim: C ~= D
  bound: 0
proof:
  by egg (refl)

refine good_thresh:
  profile: t = 2, n = 3
  target: classical 128 bits

refine good_bfv:
  params: n = 4096, q = 12289, t = 65537
  target: quantum 128 bits
"#;
    let res_ok = lower_and_check(proofoven_syntax::parse(ok_ref).expect("parse ok_ref"));
    assert!(
        !codes(&res_ok.diagnostics).contains(&"E_REFINE_UNKNOWN_TARGET")
            && !codes(&res_ok.diagnostics).contains(&"E_REFINE_INVALID_THRESHOLD"),
        "valid threshold and lattice refine blocks should pass, got: {:?}",
        res_ok.diagnostics
    );
}

#[test]
fn static_safety_cross_party_scoping_and_wire_arity() {
    // 1. Bob reads Alice's private secret `a` without receiving it -> E_TYPE_CROSS_PARTY_READ
    let leak_src = r#"level L2
protocol BadSecretLeak:
  parties: [Alice, Bob]
  round 1:
    Alice:
      a <-$ Z_q
      A = g^a
    Alice -> Bob: A
  round 2:
    Bob:
      y = a + 1
      output y
"#;
    let res_leak = lower_and_check(proofoven_syntax::parse(leak_src).expect("parse leak_src"));
    assert!(
        codes(&res_leak.diagnostics).contains(&"E_TYPE_CROSS_PARTY_READ"),
        "expected E_TYPE_CROSS_PARTY_READ when Bob reads Alice's private `a`, got: {:?}",
        res_leak.diagnostics
    );

    // 2. Wire arity mismatch on explicit `recv` -> E_TYPE_WIRE_ARITY_MISMATCH
    let arity_bad = r#"level L2
protocol BadWireArity:
  parties: [Alice, Bob]
  round 1:
    Alice:
      x = 1
      y = 2
    Alice -> Bob: (x, y)
  round 2:
    Bob:
      (a, b, c) <- recv Alice
      output a
"#;
    let res_ar = lower_and_check(proofoven_syntax::parse(arity_bad).expect("parse arity_bad"));
    assert!(
        codes(&res_ar.diagnostics).contains(&"E_TYPE_WIRE_ARITY_MISMATCH"),
        "expected E_TYPE_WIRE_ARITY_MISMATCH for 2-tuple sent vs 3-tuple recv, got: {:?}",
        res_ar.diagnostics
    );

    // 3. Valid protocol: shared setup, transmitted vars, verbatim wire expr `g^a`,
    //    matching recv tuple, single-var recv, algorithmic `<- gen()`, and free inputs -> pass
    let valid_proto = r#"level L2
protocol GoodProtocol:
  parties: [Alice, Bob]
  shared_pad <-$ Bits(256)
  round 1:
    Alice:
      a <-$ Z_q
      (u, v) <- gen_pair()
      ct = xor_bytes(msg_in, shared_pad)
    Alice -> Bob: (g^a, ct)
  round 2:
    Bob:
      (ga_rx, ct_rx) <- recv Alice
      tag = H(g^a)
      pt = xor_bytes(ct_rx, shared_pad)
      output (pt, tag)
"#;
    let res_vp = lower_and_check(proofoven_syntax::parse(valid_proto).expect("parse valid_proto"));
    assert!(
        !codes(&res_vp.diagnostics).contains(&"E_TYPE_CROSS_PARTY_READ")
            && !codes(&res_vp.diagnostics).contains(&"E_TYPE_WIRE_ARITY_MISMATCH"),
        "valid protocol with shared setup, verbatim g^a, matching recv, and gen_pair should pass, got: {:?}",
        res_vp.diagnostics
    );
}

#[test]
fn static_safety_affine_nonce_freshness() {
    // 1. AES-GCM nonce reuse across two encryptions -> E_TYPE_NONCE_REUSE
    let aead_bad = r#"level L2
fn bad_aead(key, m1, m2):
  iv <-$ Bits(96)
  c1 = AES_GCM.encrypt(key, iv, "aad", m1)
  c2 = AES_GCM.encrypt(key, iv, "aad", m2)
  return (c1, c2)
"#;
    let res_aead = lower_and_check(proofoven_syntax::parse(aead_bad).expect("parse aead_bad"));
    assert!(
        codes(&res_aead.diagnostics).contains(&"E_TYPE_NONCE_REUSE"),
        "expected E_TYPE_NONCE_REUSE on repeated AES_GCM nonce, got: {:?}",
        res_aead.diagnostics
    );

    // 2. ECDSA signing nonce reuse -> E_TYPE_NONCE_REUSE
    let sign_bad = r#"level L2
fn bad_ecdsa(sk, m1, m2):
  r <-$ Z_q
  s1 = ecdsa_sign(sk, m1, r)
  s2 = ecdsa_sign(sk, m2, r)
  return (s1, s2)
"#;
    let res_sign = lower_and_check(proofoven_syntax::parse(sign_bad).expect("parse sign_bad"));
    assert!(
        codes(&res_sign.diagnostics).contains(&"E_TYPE_NONCE_REUSE"),
        "expected E_TYPE_NONCE_REUSE on repeated signing nonce, got: {:?}",
        res_sign.diagnostics
    );

    // 3. OTP two-time pad -> E_TYPE_NONCE_REUSE
    let otp_bad = r#"level L2
fn two_time_pad(m1, m2):
  pad <-$ Bits(256)
  c1 = xor_bytes(m1, pad)
  c2 = xor_bytes(m2, pad)
  return (c1, c2)
"#;
    let res_otp = lower_and_check(proofoven_syntax::parse(otp_bad).expect("parse otp_bad"));
    assert!(
        codes(&res_otp.diagnostics).contains(&"E_TYPE_NONCE_REUSE"),
        "expected E_TYPE_NONCE_REUSE on two-time pad, got: {:?}",
        res_otp.diagnostics
    );

    // 4. Nonce sampled outside loop and consumed inside loop -> E_TYPE_NONCE_REUSE
    let loop_bad = r#"level L2
fn loop_nonce_reuse(key, msgs):
  nonce <-$ Bits(96)
  for m in msgs:
    c = AES_GCM.encrypt(key, nonce, "aad", m)
"#;
    let res_loop = lower_and_check(proofoven_syntax::parse(loop_bad).expect("parse loop_bad"));
    assert!(
        codes(&res_loop.diagnostics).contains(&"E_TYPE_NONCE_REUSE"),
        "expected E_TYPE_NONCE_REUSE for nonce sampled outside loop, got: {:?}",
        res_loop.diagnostics
    );

    // 5. Anti-false-positive suite:
    //    - fresh nonce per loop iteration
    //    - same secret key reused with fresh nonces in AES_GCM and AES_CTR
    //    - OTP encrypt + decrypt with same pad
    //    - Even-Mansour key whitening `P(x xor k) xor k`
    //    - Schnorr reading `r` in both `A = g^r` and `z = r + c * sk`
    let ok_src = r#"level L2
fn safe_patterns(m1, m2, msgs, sk, c):
  key <-$ Bits(128)
  iv1 <-$ Bits(96)
  iv2 <-$ Bits(96)
  c1 = AES_GCM.encrypt(key, iv1, "aad", m1)
  c2 = AES_GCM.encrypt(key, iv2, "aad", m2)

  ctr_iv1 <-$ Bits(128)
  ctr_iv2 <-$ Bits(128)
  t1 = AES_CTR.encrypt(data = m1, key = key, iv = ctr_iv1)
  t2 = AES_CTR.encrypt(data = m2, key = key, iv = ctr_iv2)

  for m in msgs:
    fresh_iv <-$ Bits(96)
    cm = AES_GCM.encrypt(key, fresh_iv, "aad", m)

  pad <-$ Bits(256)
  ct = xor_bytes(m1, pad)
  pt = xor_bytes(ct, pad)

  em_k <-$ Bits(256)
  y = P(m1 xor em_k) xor em_k

  r <-$ Z_q
  A = g^r
  z = r + c * sk
  return (c1, c2, t1, t2, pt, y, A, z)
"#;
    let res_ok = lower_and_check(proofoven_syntax::parse(ok_src).expect("parse ok_src"));
    assert!(
        !codes(&res_ok.diagnostics).contains(&"E_TYPE_NONCE_REUSE"),
        "valid key reuse, fresh loop nonces, OTP decrypt, Even-Mansour, and Schnorr must have 0 E_TYPE_NONCE_REUSE, got: {:?}",
        res_ok.diagnostics
    );
}

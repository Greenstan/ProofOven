//! Spec 17 Gate G-W5 Batch 3-C regression tests for `proverif.rs`.

use proofoven_engines::proverif::translate_to_proverif_with_mode;
use proofoven_engines::{
    run_proverif, translate_to_proverif, validate_proverif_model, EngineRegistry, ModelError,
    OverallEngineStatus, ProVerifExecError, ProVerifRunOptions, ProtocolRole, RecvExpect,
    RecvPatternItem, RoleStep, SecurityObligation, SymTerm, SymbolicFragment,
    SymbolicProtocolModel, ThreatModel,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

static SCRIPT_SEQ: AtomicU64 = AtomicU64::new(0);

fn base_model(name: &str, roles: Vec<ProtocolRole>) -> SymbolicProtocolModel {
    SymbolicProtocolModel {
        name: name.to_string(),
        safe_name: name.to_string(),
        threat: ThreatModel::MaliciousActive,
        roles,
        shared_keys: Vec::new(),
        session_keys: Vec::new(),
        public_msgs: Vec::new(),
        obligations: Vec::new(),
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: false,
        has_senc: false,
        has_hash: false,
        has_hmac: false,
        has_sign: false,
        has_dh: false,
        has_xor: false,
        has_diff: false,
        has_pairing: false,
        has_unframed_concat: false,
        extra_functions: Vec::new(),
    }
}

fn write_mock_proverif(script_body: &str) -> (PathBuf, PathBuf) {
    let seq = SCRIPT_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_b3c_mock_{}_{}",
        std::process::id(),
        seq
    ));
    std::fs::create_dir_all(&dir).expect("create mock dir");
    let path = dir.join("mock_proverif.sh");
    std::fs::write(&path, script_body).expect("write mock script");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = std::fs::metadata(&path).expect("meta").permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&path, perms).expect("chmod");
    }
    (dir, path)
}

#[test]
fn three_party_distinct_hosts_and_role_pair_events_no_peer_h_collapse() {
    let mut model = base_model(
        "ThreePartyRelay",
        vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "s_ab".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::FreshNonce {
                        var: "s_ac".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Tuple(vec![
                                SymTerm::Var("s_ab".to_string()),
                                SymTerm::PartyId("Alice".to_string()),
                            ])),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                    RoleStep::Send {
                        to_role: "Charlie".to_string(),
                        msg_var: "m2".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Tuple(vec![
                                SymTerm::Var("s_ac".to_string()),
                                SymTerm::PartyId("Alice".to_string()),
                            ])),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Charlie".to_string(),
                            }),
                        },
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: false,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::AencTuple {
                            items: vec![
                                RecvPatternItem::BindVar("s_ab".to_string()),
                                RecvPatternItem::BindPeer,
                            ],
                        },
                    },
                    // Bob leaks Alice's secret to Charlie in clear!
                    RoleStep::Send {
                        to_role: "Charlie".to_string(),
                        msg_var: "leak_m".to_string(),
                        msg: SymTerm::Tuple(vec![
                            SymTerm::Var("s_ab".to_string()),
                            SymTerm::PartyId("Charlie".to_string()),
                        ]),
                    },
                ],
            },
            ProtocolRole {
                name: "Charlie".to_string(),
                safe_name: "Charlie".to_string(),
                index: 2,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: false,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m2".to_string(),
                        expect: RecvExpect::AencTuple {
                            items: vec![
                                RecvPatternItem::BindVar("s_ac".to_string()),
                                RecvPatternItem::BindPeer,
                            ],
                        },
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "leak_m".to_string(),
                        expect: RecvExpect::PlainTuple {
                            items: vec![
                                RecvPatternItem::BindVar("leaked".to_string()),
                                RecvPatternItem::CheckPeer,
                            ],
                        },
                    },
                ],
            },
        ],
    );
    model.has_pke = true;
    model.obligations = vec![
        SecurityObligation::Secrecy {
            id: "sec_alice_bob".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "s_ab".to_string(),
            is_session_key: false,
        },
        SecurityObligation::Secrecy {
            id: "sec_alice_charlie".to_string(),
            role: "Alice".to_string(),
            peer: "Charlie".to_string(),
            var: "s_ac".to_string(),
            is_session_key: false,
        },
        SecurityObligation::InjectiveAgreement {
            id: "ag_alice_bob".to_string(),
            commit_role: "Alice".to_string(),
            running_role: "Bob".to_string(),
            agree_vars: vec!["s_ab".to_string()],
            running_agree_vars: vec!["s_ab".to_string()],
        },
        SecurityObligation::InjectiveAgreement {
            id: "ag_alice_charlie".to_string(),
            commit_role: "Alice".to_string(),
            running_role: "Charlie".to_string(),
            agree_vars: vec!["s_ac".to_string()],
            running_agree_vars: vec!["s_ac".to_string()],
        },
    ];

    let pv = translate_to_proverif(&model, false).expect("translate 3-party");
    assert!(validate_proverif_model(&pv.source).is_ok());

    for host in [
        "free honest_alice: host.",
        "free honest_bob: host.",
        "free honest_charlie: host.",
        "free dishI: host.",
    ] {
        assert!(pv.source.contains(host), "missing `{host}` in:\n{}", pv.source);
    }
    assert!(
        !pv.source.contains("peer_h"),
        "3-party model must not collapse peers to peer_h:\n{}",
        pv.source
    );
    assert!(
        !pv.source.contains("pk_peer"),
        "3-party model must not collapse peer keys to pk_peer:\n{}",
        pv.source
    );
    for token in [
        "peer_bob",
        "pk_bob",
        "peer_charlie",
        "pk_charlie",
        "peer_alice",
        "pk_alice",
        "event Running_Bob_Alice(host, host, bitstring).",
        "event Running_Charlie_Alice(host, host, bitstring).",
        "event Commit_Alice_Bob(host, host, bitstring).",
        "event Commit_Alice_Charlie(host, host, bitstring).",
        "event Secret_sec_alice_bob(self_h, peer_bob, s_ab)",
        "event Secret_sec_alice_charlie(self_h, peer_charlie, s_ac)",
        "(!Role_Alice(honest_alice, sk_alice))",
        "(!Role_Bob(honest_bob, sk_bob))",
        "(!Role_Charlie(honest_charlie, sk_charlie))",
    ] {
        assert!(
            pv.source.contains(token),
            "missing `{token}` in:\n{}",
            pv.source
        );
    }

    if EngineRegistry::new().probe_tool("proverif").is_available() {
        let rep = run_proverif(
            &pv.source,
            &pv.expected_obligations,
            &ProVerifRunOptions::default(),
        )
        .expect("live proverif on 3-party leak");
        assert!(
            matches!(rep.overall, OverallEngineStatus::CandidateBurnt(_)),
            "expected ProVerif to catch 3-party leak of s_ab, got {:?} (errors={:?}, warnings={:?}, obs={:?})",
            rep.overall,
            rep.errors,
            rep.warnings,
            rep.obligations
        );
    }
}

#[test]
fn exhaustive_constant_declarations_and_role_output_event() {
    let mut model = base_model(
        "ConstSweep",
        vec![ProtocolRole {
            name: "Alice".to_string(),
            safe_name: "Alice".to_string(),
            index: 0,
            peer_role: None,
            uses_own_sk: true,
            uses_peer_pk: false,
            knows_peer_initially: false,
            steps: vec![
                RoleStep::FreshNonce {
                    var: "e".to_string(),
                    is_dh_exp: true,
                },
                RoleStep::Bind {
                    var: "sig_v".to_string(),
                    term: SymTerm::Sign {
                        msg: Box::new(SymTerm::Const("c_sign_msg".to_string())),
                        sk: Box::new(SymTerm::SecKey {
                            role: "Alice".to_string(),
                        }),
                    },
                },
                RoleStep::Bind {
                    var: "dec_v".to_string(),
                    term: SymTerm::Sdec {
                        ct: Box::new(SymTerm::Const("c_sdec_ct".to_string())),
                        key: Box::new(SymTerm::Const("c_sdec_key".to_string())),
                    },
                },
                RoleStep::Bind {
                    var: "dh_v".to_string(),
                    term: SymTerm::DhExp {
                        base: Box::new(SymTerm::Gen),
                        exp: Box::new(SymTerm::Var("e".to_string())),
                    },
                },
                RoleStep::Bind {
                    var: "fn_v".to_string(),
                    term: SymTerm::FuncApp {
                        name: "my_f".to_string(),
                        args: vec![SymTerm::Const("c_func_arg".to_string())],
                    },
                },
                RoleStep::AssertEq {
                    lhs: SymTerm::Const("c_assert_lhs".to_string()),
                    rhs: SymTerm::Const("c_assert_rhs".to_string()),
                },
                RoleStep::Output {
                    term: SymTerm::Var("dh_v".to_string()),
                },
            ],
        }],
    );
    model.has_pke = true;
    model.has_sign = true;
    model.has_senc = true;
    model.has_dh = true;
    model.extra_functions = vec![("my_f".to_string(), 1)];

    let pv = translate_to_proverif(&model, false).expect("translate const sweep");
    for expected_const in [
        "const c_sign_msg: bitstring.",
        "const c_sdec_ct: bitstring.",
        "const c_sdec_key: bitstring.",
        "const c_func_arg: bitstring.",
        "const c_assert_lhs: bitstring.",
        "const c_assert_rhs: bitstring.",
    ] {
        assert!(
            pv.source.contains(expected_const),
            "missing `{expected_const}` in:\n{}",
            pv.source
        );
    }
    assert!(
        pv.source
            .contains("event RoleOutput_Alice(host, bitstring)."),
        "missing RoleOutput_Alice declaration:\n{}",
        pv.source
    );
    assert!(
        pv.source.contains("event RoleOutput_Alice(self_h, g2b(dh_v))"),
        "missing DH-converted RoleOutput_Alice emission:\n{}",
        pv.source
    );
}

#[test]
fn dedicated_ov_net_ch_avoids_collision_with_user_var_c() {
    let model = base_model(
        "VarC",
        vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "c".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Var("c".to_string()),
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "c".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Output {
                        term: SymTerm::Var("c".to_string()),
                    },
                ],
            },
        ],
    );

    let pv = translate_to_proverif(&model, false).expect("translate var c");
    assert!(pv.source.contains("free ov_net_ch: channel."));
    assert!(pv.source.contains("out(ov_net_ch, c)"));
    assert!(pv.source.contains("in(ov_net_ch, c: bitstring)"));
    assert!(!pv.source.contains("free c: channel."));
    assert!(!pv.source.contains("in(c,"));
    assert!(!pv.source.contains("out(c,"));

    if EngineRegistry::new().probe_tool("proverif").is_available() {
        let rep = run_proverif(
            &pv.source,
            &pv.expected_obligations,
            &ProVerifRunOptions::default(),
        )
        .expect("live proverif with user var c");
        assert_eq!(
            rep.overall,
            OverallEngineStatus::Proved,
            "errors={:?} warnings={:?} obs={:?}",
            rep.errors,
            rep.warnings,
            rep.obligations
        );
    }
}

#[test]
fn xor_fails_closed_without_emitting_xor_unsupported() {
    let mut model = base_model(
        "XorReject",
        vec![ProtocolRole {
            name: "Alice".to_string(),
            safe_name: "Alice".to_string(),
            index: 0,
            peer_role: None,
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: false,
            steps: vec![RoleStep::Send {
                to_role: "Alice".to_string(),
                msg_var: "m".to_string(),
                msg: SymTerm::Xor {
                    lhs: Box::new(SymTerm::Const("c_a".to_string())),
                    rhs: Box::new(SymTerm::Const("c_b".to_string())),
                },
            }],
        }],
    );
    model.has_xor = true;

    let err = translate_to_proverif_with_mode(&model, false, false).expect_err("has_xor must err");
    assert_eq!(
        err,
        "ProVerif does not faithfully support associative-commutative XOR; use Tamarin for XOR protocols"
    );
    assert!(matches!(
        translate_to_proverif(&model, false),
        Err(ModelError::UnsupportedConstruct(_))
    ));

    // Even if a hand-crafted model leaves `has_xor == false`, `SymTerm::Xor` must still fail closed.
    model.has_xor = false;
    let err2 = translate_to_proverif(&model, false).expect_err("SymTerm::Xor must err");
    assert!(matches!(err2, ModelError::UnsupportedConstruct(_)));
}

#[test]
fn assert_eq_precedes_indented_role_complete_and_catches_vacuity_live() {
    let mut model = base_model(
        "VacuousAssert",
        vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "na".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Tuple(vec![
                                SymTerm::Var("na".to_string()),
                                SymTerm::PartyId("Alice".to_string()),
                            ])),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "m2".to_string(),
                        expect: RecvExpect::AencSingle {
                            item: RecvPatternItem::CheckVar("na".to_string()),
                        },
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: false,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::AencTuple {
                            items: vec![
                                RecvPatternItem::BindVar("na_rec".to_string()),
                                RecvPatternItem::BindPeer,
                            ],
                        },
                    },
                    RoleStep::AssertEq {
                        lhs: SymTerm::Var("na_rec".to_string()),
                        rhs: SymTerm::Hash(Box::new(SymTerm::Const("c_magic".to_string()))),
                    },
                    RoleStep::Send {
                        to_role: "Alice".to_string(),
                        msg_var: "m2".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Var("na_rec".to_string())),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Alice".to_string(),
                            }),
                        },
                    },
                ],
            },
        ],
    );
    model.has_pke = true;
    model.has_hash = true;

    let pv = translate_to_proverif(&model, false).expect("translate vacuous assert");
    let assert_idx = pv
        .source
        .find("if na_rec = hash(c_magic) then")
        .expect("if assert_eq");
    let comp_idx = pv
        .source
        .find("event RoleComplete_Bob(self_h, peer_h)")
        .expect("RoleComplete_Bob emission");
    assert!(
        assert_idx < comp_idx,
        "AssertEq must precede RoleComplete_Bob:\n{}",
        pv.source
    );
    let if_line = pv
        .source
        .lines()
        .find(|l| l.contains("if na_rec = hash(c_magic) then"))
        .expect("if line");
    let comp_line = pv
        .source
        .lines()
        .find(|l| l.contains("event RoleComplete_Bob(self_h, peer_h)"))
        .expect("comp line");
    let if_indent = if_line.len() - if_line.trim_start().len();
    let comp_indent = comp_line.len() - comp_line.trim_start().len();
    assert!(
        comp_indent > if_indent,
        "RoleComplete_Bob must be indented inside AssertEq continuation"
    );

    if EngineRegistry::new().probe_tool("proverif").is_available() {
        let rep = run_proverif(
            &pv.source,
            &pv.expected_obligations,
            &ProVerifRunOptions::default(),
        )
        .expect("live proverif on vacuous assert");
        assert!(
            matches!(rep.overall, OverallEngineStatus::ModelIllformed(_)),
            "expected ModelIllformed on honest-vacuous protocol, got {:?} (obs={:?})",
            rep.overall,
            rep.obligations
        );
    }
}

#[test]
fn additive_diff_mode_false_renders_left_and_trace_queries() {
    let mut model = base_model(
        "AdditiveDiff",
        vec![ProtocolRole {
            name: "Alice".to_string(),
            safe_name: "Alice".to_string(),
            index: 0,
            peer_role: Some("Bob".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::FreshNonce {
                    var: "sec".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::Send {
                    to_role: "Bob".to_string(),
                    msg_var: "m1".to_string(),
                    msg: SymTerm::Diff {
                        left: Box::new(SymTerm::Const("c_left".to_string())),
                        right: Box::new(SymTerm::Const("c_right".to_string())),
                    },
                },
            ],
        }],
    );
    model.has_diff = true;
    model.obligations = vec![
        SecurityObligation::Secrecy {
            id: "sec_alice_sec".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "sec".to_string(),
            is_session_key: false,
        },
        SecurityObligation::DiffEquiv {
            id: "diff_equiv".to_string(),
        },
    ];

    let trace =
        translate_to_proverif_with_mode(&model, false, false).expect("translate trace mode");
    assert!(!trace.is_equiv);
    let body = trace
        .source
        .split("let Role_Alice")
        .nth(1)
        .expect("Role_Alice body");
    assert!(body.contains("out(ov_net_ch, c_left)"), "body={body}");
    assert!(!body.contains("choice["), "body={body}");
    assert!(!body.contains("c_right"), "body={body}");
    assert!(trace
        .source
        .contains("query x: host, y: host; event(RoleComplete_Alice(x, y))."));
    assert!(trace
        .source
        .contains("query a: host, b: host, s: bitstring; event(Secret_sec_alice_sec(a, b, s)) && attacker(s)."));

    let eq_lr =
        translate_to_proverif_with_mode(&model, false, true).expect("translate equiv mode lr");
    assert!(eq_lr.is_equiv);
    assert!(eq_lr.source.contains("choice[c_left, c_right]"));
    assert_eq!(eq_lr.expected_obligations.len(), 1);
    assert_eq!(eq_lr.expected_obligations[0].0, "Observational equivalence");

    let eq_rl =
        translate_to_proverif_with_mode(&model, true, true).expect("translate equiv mode rl");
    assert!(eq_rl.is_equiv);
    assert!(eq_rl.source.contains("choice[c_right, c_left]"));
}

#[test]
fn binary_override_version_guard_fails_closed_and_preserves_actual_banner() {
    let pv = "free ov_net_ch: channel.\nprocess 0\n";

    // 1. Unparseable version banner
    let (d1, p1) = write_mock_proverif("#!/bin/sh\necho 'garbage banner without version'\nexit 0\n");
    let err1 = run_proverif(
        pv,
        &[],
        &ProVerifRunOptions {
            binary_override: Some(p1),
            ..Default::default()
        },
    )
    .expect_err("unparseable banner must fail closed");
    assert!(matches!(err1, ProVerifExecError::Unavailable { .. }), "{err1:?}");
    let _ = std::fs::remove_dir_all(d1);

    // 2. Empty/missing banner
    let (d2, p2) = write_mock_proverif("#!/bin/sh\nexit 0\n");
    let err2 = run_proverif(
        pv,
        &[],
        &ProVerifRunOptions {
            binary_override: Some(p2),
            ..Default::default()
        },
    )
    .expect_err("empty banner must fail closed");
    assert!(matches!(err2, ProVerifExecError::Unavailable { .. }), "{err2:?}");
    let _ = std::fs::remove_dir_all(d2);

    // 3. Outdated ProVerif 2.04
    let (d3, p3) = write_mock_proverif("#!/bin/sh\necho 'Proverif 2.04. Old release'\nexit 0\n");
    let err3 = run_proverif(
        pv,
        &[],
        &ProVerifRunOptions {
            binary_override: Some(p3),
            ..Default::default()
        },
    )
    .expect_err("2.04 must fail closed");
    assert!(matches!(err3, ProVerifExecError::Unavailable { .. }), "{err3:?}");
    let _ = std::fs::remove_dir_all(d3);

    // 4. Timeout on version probe
    let (d4, p4) = write_mock_proverif("#!/bin/sh\nsleep 10\n");
    let err4 = run_proverif(
        pv,
        &[],
        &ProVerifRunOptions {
            binary_override: Some(p4),
            timeout: Duration::from_secs(2),
            ..Default::default()
        },
    )
    .expect_err("timed-out version probe must fail closed");
    assert!(matches!(err4, ProVerifExecError::Unavailable { .. }), "{err4:?}");
    let _ = std::fs::remove_dir_all(d4);

    // 5. Valid newer version preserves actual banner and never fabricates "2.05"
    let (d5, p5) = write_mock_proverif(
        "#!/bin/sh\nif [ \"$1\" = \"-help\" ]; then\n  echo 'Proverif 2.06. Custom build'\n  exit 0\nfi\necho 'Verification summary:'\necho '--------------------------------------------------------------'\necho 'Observational equivalence is true.'\necho '--------------------------------------------------------------'\nexit 0\n",
    );
    let rep = run_proverif(
        pv,
        &[(
            "Observational equivalence".to_string(),
            proofoven_engines::ObligationKind::Equivalence,
        )],
        &ProVerifRunOptions {
            binary_override: Some(p5),
            ..Default::default()
        },
    )
    .expect("valid 2.06 mock should run");
    assert_eq!(
        rep.version.as_deref(),
        Some("Proverif 2.06. Custom build"),
        "must preserve actual parsed banner, never default to 2.05"
    );
    assert_eq!(rep.overall, OverallEngineStatus::Proved);
    let _ = std::fs::remove_dir_all(d5);
}

#[test]
fn recv_hoists_over_total_pure_dh_bind_but_not_fallible_diff_or_checked_bind() {
    // 1. Total pure DH bind `let B = exp(g, b)` and `new b` commute past `in(ov_net_ch, A: G)`.
    let mut dh_model = base_model(
        "DhHoist",
        vec![ProtocolRole {
            name: "Bob".to_string(),
            safe_name: "Bob".to_string(),
            index: 0,
            peer_role: Some("Alice".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::FreshNonce {
                    var: "b".to_string(),
                    is_dh_exp: true,
                },
                RoleStep::Bind {
                    var: "B".to_string(),
                    term: SymTerm::DhExp {
                        base: Box::new(SymTerm::Gen),
                        exp: Box::new(SymTerm::Var("b".to_string())),
                    },
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "A".to_string(),
                    expect: RecvExpect::RawVar,
                },
                RoleStep::Send {
                    to_role: "Alice".to_string(),
                    msg_var: "B".to_string(),
                    msg: SymTerm::Var("B".to_string()),
                },
            ],
        }],
    );
    dh_model.has_dh = true;
    let pv_dh = translate_to_proverif(&dh_model, false).expect("translate DhHoist");
    let pos_in = pv_dh
        .source
        .find("in(ov_net_ch, A: G);")
        .expect("missing in(ov_net_ch, A: G);");
    let pos_new = pv_dh
        .source
        .find("new b: exponent;")
        .expect("missing new b: exponent;");
    let pos_let = pv_dh
        .source
        .find("let B = exp(g, b) in")
        .expect("missing let B = exp(g, b) in");
    assert!(
        pos_in < pos_new && pos_new < pos_let,
        "Recv must hoist before `new b` and `let B = exp(g, b)`:\n{}",
        pv_dh.source
    );

    // 2. Fallible `Sdec` bind blocks hoisting.
    let mut sdec_model = base_model(
        "NoHoistSdec",
        vec![ProtocolRole {
            name: "Bob".to_string(),
            safe_name: "Bob".to_string(),
            index: 0,
            peer_role: Some("Alice".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::Bind {
                    var: "pt".to_string(),
                    term: SymTerm::Sdec {
                        ct: Box::new(SymTerm::Const("c_ct".to_string())),
                        key: Box::new(SymTerm::Const("c_k".to_string())),
                    },
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m".to_string(),
                    expect: RecvExpect::RawVar,
                },
            ],
        }],
    );
    sdec_model.has_senc = true;
    let pv_sdec = translate_to_proverif(&sdec_model, false).expect("translate NoHoistSdec");
    let pos_sdec = pv_sdec
        .source
        .find("let pt = sdec(c_ct, c_k) in")
        .expect("missing sdec bind");
    let pos_in_sdec = pv_sdec
        .source
        .find("in(ov_net_ch, m: bitstring);")
        .expect("missing in m");
    assert!(
        pos_sdec < pos_in_sdec,
        "Recv must NOT hoist ahead of fallible Sdec bind:\n{}",
        pv_sdec.source
    );

    // 3. `Diff` bind blocks hoisting.
    let mut diff_model = base_model(
        "NoHoistDiff",
        vec![ProtocolRole {
            name: "Bob".to_string(),
            safe_name: "Bob".to_string(),
            index: 0,
            peer_role: Some("Alice".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::Bind {
                    var: "d".to_string(),
                    term: SymTerm::Diff {
                        left: Box::new(SymTerm::Const("c_l".to_string())),
                        right: Box::new(SymTerm::Const("c_r".to_string())),
                    },
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m".to_string(),
                    expect: RecvExpect::RawVar,
                },
            ],
        }],
    );
    diff_model.has_diff = true;
    let pv_diff = translate_to_proverif(&diff_model, false).expect("translate NoHoistDiff");
    let pos_diff = pv_diff
        .source
        .find("let d = choice[c_l, c_r] in")
        .expect("missing choice bind");
    let pos_in_diff = pv_diff
        .source
        .find("in(ov_net_ch, m: bitstring);")
        .expect("missing in m");
    assert!(
        pos_diff < pos_in_diff,
        "Recv must NOT hoist ahead of Diff bind:\n{}",
        pv_diff.source
    );

    // 4. Pure bind whose variable is referenced by `RecvPatternItem::CheckVar` blocks hoisting.
    let chk_model = base_model(
        "NoHoistCheckVar",
        vec![ProtocolRole {
            name: "Bob".to_string(),
            safe_name: "Bob".to_string(),
            index: 0,
            peer_role: Some("Alice".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::Bind {
                    var: "tag".to_string(),
                    term: SymTerm::Const("c_tag".to_string()),
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m".to_string(),
                    expect: RecvExpect::PlainTuple {
                        items: vec![
                            RecvPatternItem::CheckVar("tag".to_string()),
                            RecvPatternItem::BindVar("payload".to_string()),
                        ],
                    },
                },
            ],
        }],
    );
    let pv_chk = translate_to_proverif(&chk_model, false).expect("translate NoHoistCheckVar");
    let pos_tag = pv_chk
        .source
        .find("let tag = c_tag in")
        .expect("missing tag bind");
    let pos_in_chk = pv_chk
        .source
        .find("in(ov_net_ch, m: bitstring);")
        .expect("missing in m");
    assert!(
        pos_tag < pos_in_chk,
        "Recv must NOT hoist ahead of CheckVar-referenced bind:\n{}",
        pv_chk.source
    );
}

#[test]
fn h1_recv_hoisting_blocks_non_raw_and_sensitive_steps() {
    // 1. AencTuple with BindPeer must NOT hoist past FreshNonce.
    let mut aenc_model = base_model(
        "NoHoistAencBindPeer",
        vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "na".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Tuple(vec![
                                SymTerm::Var("na".to_string()),
                                SymTerm::PartyId("Alice".to_string()),
                            ])),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: false,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "nb".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::AencTuple {
                            items: vec![
                                RecvPatternItem::BindVar("na_rec".to_string()),
                                RecvPatternItem::BindPeer,
                            ],
                        },
                    },
                ],
            },
        ],
    );
    aenc_model.has_pke = true;
    let pv_aenc = translate_to_proverif(&aenc_model, false).expect("translate NoHoistAencBindPeer");
    let bob_body = pv_aenc
        .source
        .split("let Role_Bob")
        .nth(1)
        .expect("Role_Bob body");
    assert!(
        bob_body.find("new nb: bitstring;").expect("new nb")
            < bob_body.find("in(ov_net_ch, m1: bitstring);").expect("in m1"),
        "AencTuple/BindPeer Recv must NOT hoist ahead of FreshNonce:\n{bob_body}"
    );

    // 2. FreshNonce with a Secrecy obligation blocks RawVar Recv hoisting.
    let mut sec_model = base_model(
        "NoHoistSecNonce",
        vec![ProtocolRole {
            name: "Bob".to_string(),
            safe_name: "Bob".to_string(),
            index: 0,
            peer_role: Some("Alice".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::FreshNonce {
                    var: "sec_n".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m".to_string(),
                    expect: RecvExpect::RawVar,
                },
            ],
        }],
    );
    sec_model.obligations = vec![SecurityObligation::Secrecy {
        id: "sec_bob".to_string(),
        role: "Bob".to_string(),
        peer: "Alice".to_string(),
        var: "sec_n".to_string(),
        is_session_key: false,
    }];
    let pv_sec = translate_to_proverif(&sec_model, false).expect("translate NoHoistSecNonce");
    assert!(
        pv_sec.source.find("new sec_n: bitstring;").expect("new sec_n")
            < pv_sec.source.find("in(ov_net_ch, m: bitstring);").expect("in m"),
        "RawVar Recv must NOT hoist ahead of Secrecy FreshNonce:\n{}",
        pv_sec.source
    );

    // 3. Bind referencing PartyId / PubKey blocks RawVar Recv hoisting.
    let mut bind_id_pk_model = base_model(
        "NoHoistPartyIdPubKey",
        vec![ProtocolRole {
            name: "Bob".to_string(),
            safe_name: "Bob".to_string(),
            index: 0,
            peer_role: Some("Alice".to_string()),
            uses_own_sk: false,
            uses_peer_pk: true,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::Bind {
                    var: "pid".to_string(),
                    term: SymTerm::PartyId("Alice".to_string()),
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m1".to_string(),
                    expect: RecvExpect::RawVar,
                },
                RoleStep::Bind {
                    var: "pk_v".to_string(),
                    term: SymTerm::PubKey {
                        role: "Alice".to_string(),
                    },
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m2".to_string(),
                    expect: RecvExpect::RawVar,
                },
            ],
        }],
    );
    bind_id_pk_model.has_pke = true;
    let pv_id_pk =
        translate_to_proverif(&bind_id_pk_model, false).expect("translate NoHoistPartyIdPubKey");
    let body_id_pk = pv_id_pk
        .source
        .split("let Role_Bob")
        .nth(1)
        .expect("Role_Bob body");
    assert!(
        body_id_pk.find("let pid = peer_h in").expect("let pid")
            < body_id_pk
                .find("in(ov_net_ch, m1: bitstring);")
                .expect("in m1"),
        "RawVar Recv must NOT hoist ahead of PartyId Bind:\n{body_id_pk}"
    );
    assert!(
        body_id_pk.find("let pk_v = pk_peer in").expect("let pk_v")
            < body_id_pk
                .find("in(ov_net_ch, m2: bitstring);")
                .expect("in m2"),
        "RawVar Recv must NOT hoist ahead of PubKey Bind:\n{body_id_pk}"
    );

    // 4. Bind referencing SecKey blocks RawVar Recv hoisting.
    let mut bind_sk_model = base_model(
        "NoHoistSecKey",
        vec![ProtocolRole {
            name: "Bob".to_string(),
            safe_name: "Bob".to_string(),
            index: 0,
            peer_role: Some("Alice".to_string()),
            uses_own_sk: true,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::Bind {
                    var: "sk_alias".to_string(),
                    term: SymTerm::SecKey {
                        role: "Bob".to_string(),
                    },
                },
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m_sk".to_string(),
                    expect: RecvExpect::RawVar,
                },
            ],
        }],
    );
    bind_sk_model.has_pke = true;
    let pv_sk = translate_to_proverif(&bind_sk_model, false).expect("translate NoHoistSecKey");
    let body_sk = pv_sk
        .source
        .split("let Role_Bob")
        .nth(1)
        .expect("Role_Bob body");
    assert!(
        body_sk.find("let sk_alias = sk_self in").expect("let sk_alias")
            < body_sk
                .find("in(ov_net_ch, m_sk: bitstring);")
                .expect("in m_sk"),
        "RawVar Recv must NOT hoist ahead of SecKey Bind:\n{body_sk}"
    );

    // 5. Responder run_vars on FreshNonce, FreshSessionKey, and Bind block RawVar Recv hoisting.
    let mut run_vars_model = base_model(
        "NoHoistRunVars",
        vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "rn".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::FreshSessionKey {
                        var: "rk".to_string(),
                    },
                    RoleStep::Bind {
                        var: "rb".to_string(),
                        term: SymTerm::Const("c_rb".to_string()),
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "rn".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::FreshSessionKey {
                        var: "rk".to_string(),
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m2".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Bind {
                        var: "rb".to_string(),
                        term: SymTerm::Const("c_rb".to_string()),
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m3".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                ],
            },
        ],
    );
    run_vars_model.obligations = vec![SecurityObligation::InjectiveAgreement {
        id: "ag_rv".to_string(),
        commit_role: "Alice".to_string(),
        running_role: "Bob".to_string(),
        agree_vars: vec!["rn".to_string(), "rk".to_string(), "rb".to_string()],
        running_agree_vars: vec!["rn".to_string(), "rk".to_string(), "rb".to_string()],
    }];
    let pv_rv = translate_to_proverif(&run_vars_model, false).expect("translate NoHoistRunVars");
    let body_rv = pv_rv
        .source
        .split("let Role_Bob")
        .nth(1)
        .expect("Role_Bob body");
    assert!(
        body_rv.find("new rn: bitstring;").expect("new rn")
            < body_rv.find("in(ov_net_ch, m1: bitstring);").expect("in m1"),
        "RawVar Recv must NOT hoist ahead of run_var FreshNonce:\n{body_rv}"
    );
    assert!(
        body_rv.find("new rk: bitstring;").expect("new rk")
            < body_rv.find("in(ov_net_ch, m2: bitstring);").expect("in m2"),
        "RawVar Recv must NOT hoist ahead of run_var FreshSessionKey:\n{body_rv}"
    );
    assert!(
        body_rv.find("let rb = c_rb in").expect("let rb")
            < body_rv.find("in(ov_net_ch, m3: bitstring);").expect("in m3"),
        "RawVar Recv must NOT hoist ahead of run_var Bind:\n{body_rv}"
    );
}

#[test]
fn m1_two_party_second_bind_peer_checks_equality_instead_of_shadowing() {
    let mut model = base_model(
        "TwoPartyDoubleBindPeer",
        vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "n1".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::FreshNonce {
                        var: "n2".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Tuple(vec![
                                SymTerm::Var("n1".to_string()),
                                SymTerm::PartyId("Alice".to_string()),
                            ])),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m2".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Tuple(vec![
                                SymTerm::Var("n2".to_string()),
                                SymTerm::PartyId("Alice".to_string()),
                            ])),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: false,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::AencTuple {
                            items: vec![
                                RecvPatternItem::BindVar("n1_rec".to_string()),
                                RecvPatternItem::BindPeer,
                            ],
                        },
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m2".to_string(),
                        expect: RecvExpect::AencTuple {
                            items: vec![
                                RecvPatternItem::BindVar("n2_rec".to_string()),
                                RecvPatternItem::BindPeer,
                            ],
                        },
                    },
                ],
            },
        ],
    );
    model.has_pke = true;

    let pv = translate_to_proverif(&model, false).expect("translate TwoPartyDoubleBindPeer");
    assert!(validate_proverif_model(&pv.source).is_ok());
    let bob_body = pv.source.split("let Role_Bob").nth(1).expect("Role_Bob body");
    assert_eq!(
        bob_body.matches("peer_h: host").count(),
        1,
        "2-party BindPeer must bind peer_h: host only once:\n{bob_body}"
    );
    assert!(
        bob_body.contains("let (=tag_m2, n2_rec: bitstring, =peer_h) = adec(m2, sk_self) in"),
        "2-party second BindPeer must emit =peer_h:\n{bob_body}"
    );
}

#[test]
fn m9_pke_plus_psk_emits_matching_arity_and_no_duplicate_peer_h() {
    let mut model = base_model(
        "PkePlusPsk",
        vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "na".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Tuple(vec![
                                SymTerm::Senc {
                                    msg: Box::new(SymTerm::Var("na".to_string())),
                                    key: Box::new(SymTerm::SymKey("k_ab".to_string())),
                                },
                                SymTerm::PartyId("Alice".to_string()),
                            ])),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: false,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::AencTuple {
                            items: vec![
                                RecvPatternItem::BindVar("enc_na".to_string()),
                                RecvPatternItem::BindPeer,
                            ],
                        },
                    },
                    RoleStep::Bind {
                        var: "na_rec".to_string(),
                        term: SymTerm::Sdec {
                            ct: Box::new(SymTerm::Var("enc_na".to_string())),
                            key: Box::new(SymTerm::SymKey("k_ab".to_string())),
                        },
                    },
                    RoleStep::Output {
                        term: SymTerm::Var("na_rec".to_string()),
                    },
                ],
            },
        ],
    );
    model.has_pke = true;
    model.has_senc = true;
    model.shared_keys = vec!["k_ab".to_string()];

    let pv = translate_to_proverif(&model, false).expect("translate PkePlusPsk");
    assert!(validate_proverif_model(&pv.source).is_ok());
    for token in [
        "let Role_Alice(self_h: host, sk_self: skey, k_ab: bitstring) =",
        "let Role_Bob(self_h: host, sk_self: skey, k_ab: bitstring) =",
        "new k_ab_ab: bitstring;",
        "(!Role_Alice(honest_alice, sk_alice, k_ab_ab))",
        "(!Role_Alice(honest_bob, sk_bob, k_ab_ab))",
        "(!Role_Bob(honest_alice, sk_alice, k_ab_ab))",
        "(!Role_Bob(honest_bob, sk_bob, k_ab_ab))",
    ] {
        assert!(
            pv.source.contains(token),
            "missing `{token}` in:\n{}",
            pv.source
        );
    }
    let alice_def = pv
        .source
        .lines()
        .find(|l| l.starts_with("let Role_Alice("))
        .expect("Role_Alice header");
    assert!(
        !alice_def.contains("peer_h"),
        "PKE+PSK Role_Alice header must not duplicate peer_h: {alice_def}"
    );
    let bob_body = pv
        .source
        .split("let Role_Bob(")
        .nth(1)
        .expect("Role_Bob body")
        .split("\nprocess\n")
        .next()
        .expect("Role_Bob before process");
    assert!(
        bob_body.contains("peer_h: host"),
        "PKE+PSK Role_Bob with knows_peer_initially=false must bind peer_h: host:\n{bob_body}"
    );
    assert!(
        bob_body.contains("get pkTable(=peer_h, pk_peer) in"),
        "PKE+PSK Role_Bob must fetch pkTable after BindPeer:\n{bob_body}"
    );
}

#[test]
fn low8_diff_mode_on_non_diff_protocol_returns_err() {
    let model = base_model(
        "NonDiff",
        vec![ProtocolRole {
            name: "Alice".to_string(),
            safe_name: "Alice".to_string(),
            index: 0,
            peer_role: None,
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: false,
            steps: vec![RoleStep::FreshNonce {
                var: "n".to_string(),
                is_dh_exp: false,
            }],
        }],
    );

    let err = translate_to_proverif_with_mode(&model, false, true)
        .expect_err("diff_mode=true on non-diff model must error");
    assert_eq!(err, "diff_mode requested for non-diff protocol");
}

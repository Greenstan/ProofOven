//! Spec 17 Gate G-W5 Batch 3 (B3-E) regression tests for `replay.rs` and `combine.rs`.

use proofoven_engines::combine::{combine_reports, EngineVerdictKind};
#[cfg(unix)]
use proofoven_engines::combine::{verify_symbolic_protocol, EngineSelection, VerifyOptions};
use proofoven_engines::ir_model::{
    ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SecurityObligation, SymTerm,
    SymbolicFragment, SymbolicProtocolModel, ThreatModel,
};
#[cfg(unix)]
use proofoven_engines::proverif::ProVerifRunOptions;
use proofoven_engines::replay::replay_symbolic_attack;
use proofoven_engines::status::{
    ObligationStatus, OverallEngineStatus, ParsedAttackWitness, ParsedEngineReport, WitnessKind,
};
#[cfg(unix)]
use proofoven_engines::tamarin::TamarinRunOptions;
#[cfg(unix)]
use proofoven_ir::lower_and_check;
#[cfg(unix)]
use proofoven_syntax::parse;
use std::collections::BTreeMap;
use std::path::PathBuf;
#[cfg(unix)]
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(unix)]
use std::time::{Duration, SystemTime, UNIX_EPOCH};

#[cfg(unix)]
static MOCK_SEQ: AtomicU64 = AtomicU64::new(0);

fn base_report(engine: &str, version: Option<&str>, overall: OverallEngineStatus) -> ParsedEngineReport {
    ParsedEngineReport {
        engine: engine.to_string(),
        version: version.map(ToOwned::to_owned),
        exit_code: Some(0),
        timed_out: false,
        obligations: BTreeMap::new(),
        missing_obligations: Vec::new(),
        duplicate_obligations: Vec::new(),
        warnings: Vec::new(),
        errors: Vec::new(),
        advisories: Vec::new(),
        unrecognized_lines: Vec::new(),
        overall,
    }
}

fn sec_witness(engine: &str, id: &str) -> ParsedAttackWitness {
    ParsedAttackWitness {
        engine: engine.to_string(),
        property: id.to_string(),
        kind: WitnessKind::Secrecy {
            term: id.to_string(),
        },
        attacker_term: Some("s".to_string()),
        trace_lines: vec!["solve(KU(s))".to_string()],
        raw_excerpt: "solve(KU(s))".to_string(),
    }
}

fn diff_witness() -> ParsedAttackWitness {
    ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: "Observational_equivalence".to_string(),
        kind: WitnessKind::EquivalenceDivergence,
        attacker_term: None,
        trace_lines: vec!["diff divergence".to_string()],
        raw_excerpt: "diff divergence".to_string(),
    }
}

fn simple_leak_model(name: &str) -> SymbolicProtocolModel {
    SymbolicProtocolModel {
        name: name.to_string(),
        safe_name: name.to_string(),
        threat: ThreatModel::MaliciousActive,
        roles: vec![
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
                        var: "s".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Var("s".to_string()),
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
                steps: vec![RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "x".to_string(),
                    expect: RecvExpect::RawVar,
                }],
            },
        ],
        shared_keys: Vec::new(),
        session_keys: Vec::new(),
        public_msgs: Vec::new(),
        obligations: vec![SecurityObligation::Secrecy {
            id: "sec_s".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "s".to_string(),
            is_session_key: false,
        }],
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

fn nest_hash(inner: SymTerm, depth: usize) -> SymTerm {
    let mut t = inner;
    for _ in 0..depth {
        t = SymTerm::Hash(Box::new(t));
    }
    t
}

#[test]
fn rt_3_2_peer_agent_immutable_and_dishonest_taint_sticks() {
    // Alice starts with knows_peer_initially=false so BindPeer sets peer_agent on Msg1.
    // If Msg1 binds DishonestI, Msg2 trying BindPeer with Alice MUST fail (immutable),
    // and Alice sending `s` encrypted to DishonestI MUST NOT count as an honest-peer leak.
    let model = SymbolicProtocolModel {
        name: "TaintSticky".to_string(),
        safe_name: "TaintSticky".to_string(),
        threat: ThreatModel::MaliciousActive,
        roles: vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: false,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "s".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::PlainTuple {
                            items: vec![
                                RecvPatternItem::BindPeer,
                                RecvPatternItem::BindVar("tag1".to_string()),
                            ],
                        },
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m_out".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Var("s".to_string())),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "m2".to_string(),
                        expect: RecvExpect::PlainTuple {
                            items: vec![
                                RecvPatternItem::BindPeer,
                                RecvPatternItem::BindVar("tag2".to_string()),
                            ],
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
                knows_peer_initially: true,
                steps: vec![RoleStep::Send {
                    to_role: "Alice".to_string(),
                    msg_var: "b1".to_string(),
                    msg: SymTerm::Tuple(vec![
                        SymTerm::PartyId("Bob".to_string()),
                        SymTerm::Const("hello".to_string()),
                    ]),
                }],
            },
        ],
        shared_keys: Vec::new(),
        session_keys: Vec::new(),
        public_msgs: vec!["hello".to_string()],
        obligations: vec![SecurityObligation::Secrecy {
            id: "sec_s".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "s".to_string(),
            is_session_key: false,
        }],
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: true,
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
    };
    let rv = replay_symbolic_attack(&model, &sec_witness("tamarin", "sec_s"));
    assert!(
        !rv.reexecuted_verified,
        "session bound to DishonestI must stay tainted and reject BindPeer rebinding to honest peer: {rv:?}"
    );
}

#[test]
fn ext_gw5_06_three_party_schedule_replays_role_2_leak() {
    // Role 2 (Server) holds the relay bug; previously only roles 0 and 1 were scheduled.
    let model = SymbolicProtocolModel {
        name: "ThreePartyRelay".to_string(),
        safe_name: "ThreePartyRelay".to_string(),
        threat: ThreatModel::MaliciousActive,
        roles: vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Server".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "s".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Server".to_string(),
                        msg_var: "m1".to_string(),
                        msg: SymTerm::Senc {
                            msg: Box::new(SymTerm::Var("s".to_string())),
                            key: Box::new(SymTerm::SymKey("k_as".to_string())),
                        },
                    },
                ],
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Server".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![RoleStep::Recv {
                    from_role: "Server".to_string(),
                    msg_var: "got".to_string(),
                    expect: RecvExpect::RawVar,
                }],
            },
            ProtocolRole {
                name: "Server".to_string(),
                safe_name: "Server".to_string(),
                index: 2,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: false,
                uses_peer_pk: false,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "ct".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Bind {
                        var: "plain".to_string(),
                        term: SymTerm::Sdec {
                            ct: Box::new(SymTerm::Var("ct".to_string())),
                            key: Box::new(SymTerm::SymKey("k_as".to_string())),
                        },
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "leak".to_string(),
                        msg: SymTerm::Var("plain".to_string()),
                    },
                ],
            },
        ],
        shared_keys: vec!["k_as".to_string()],
        session_keys: Vec::new(),
        public_msgs: Vec::new(),
        obligations: vec![SecurityObligation::Secrecy {
            id: "sec_s".to_string(),
            role: "Alice".to_string(),
            peer: "Server".to_string(),
            var: "s".to_string(),
            is_session_key: false,
        }],
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: false,
        has_senc: true,
        has_hash: false,
        has_hmac: false,
        has_sign: false,
        has_dh: false,
        has_xor: false,
        has_diff: false,
        has_pairing: false,
        has_unframed_concat: false,
        extra_functions: Vec::new(),
    };
    let rv = replay_symbolic_attack(&model, &sec_witness("tamarin", "sec_s"));
    assert!(
        rv.reexecuted_verified,
        "3-party schedule must include role 2 (Server) so relay leak replays: {rv:?}"
    );
}

#[test]
fn rt_6_15_can_derive_checks_const_and_agent_before_depth_zero() {
    // Target `s = H^5(Const("leaf_const"))` and `t = H^5(Agent("Bob"))`.
    // At MAX_DERIVE_DEPTH=5, the leaf is reached at depth=0; Const and Agent must still succeed.
    for (id, leaf) in [
        ("sec_const_leaf", SymTerm::Const("leaf_const".to_string())),
        ("sec_agent_leaf", SymTerm::PartyId("Bob".to_string())),
    ] {
        let model = SymbolicProtocolModel {
            name: format!("DepthLeaf_{id}"),
            safe_name: format!("DepthLeaf_{id}"),
            threat: ThreatModel::MaliciousActive,
            roles: vec![
                ProtocolRole {
                    name: "Alice".to_string(),
                    safe_name: "Alice".to_string(),
                    index: 0,
                    peer_role: Some("Bob".to_string()),
                    uses_own_sk: false,
                    uses_peer_pk: false,
                    knows_peer_initially: true,
                    steps: vec![
                        RoleStep::Bind {
                            var: "target".to_string(),
                            term: nest_hash(leaf, 5),
                        },
                        RoleStep::Output {
                            term: SymTerm::Var("target".to_string()),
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
                    steps: Vec::new(),
                },
            ],
            shared_keys: Vec::new(),
            session_keys: Vec::new(),
            public_msgs: Vec::new(),
            obligations: vec![SecurityObligation::Secrecy {
                id: id.to_string(),
                role: "Alice".to_string(),
                peer: "Bob".to_string(),
                var: "target".to_string(),
                is_session_key: false,
            }],
            fragment: SymbolicFragment::SharedSubterm,
            has_pke: false,
            has_senc: false,
            has_hash: true,
            has_hmac: false,
            has_sign: false,
            has_dh: false,
            has_xor: false,
            has_diff: false,
            has_pairing: false,
        has_unframed_concat: false,
            extra_functions: Vec::new(),
        };
        let rv = replay_symbolic_attack(&model, &sec_witness("tamarin", id));
        assert!(
            rv.reexecuted_verified,
            "depth-5 derivation ending in Const/Agent leaf must succeed ({id}): {rv:?}"
        );
    }
}

#[test]
fn rt_6_9_const_flood_does_not_starve_saturate_intruder() {
    let mut model = simple_leak_model("ConstFlood");
    model.public_msgs = (0..560).map(|i| format!("pad_{i:04}")).collect();
    model.roles[0].steps = vec![
        RoleStep::FreshNonce {
            var: "s".to_string(),
            is_dh_exp: false,
        },
        RoleStep::FreshSessionKey {
            var: "k".to_string(),
        },
        RoleStep::Send {
            to_role: "Bob".to_string(),
            msg_var: "m1".to_string(),
            msg: SymTerm::Tuple(vec![
                SymTerm::Const("hdr".to_string()),
                SymTerm::Senc {
                    msg: Box::new(SymTerm::Var("s".to_string())),
                    key: Box::new(SymTerm::Var("k".to_string())),
                },
                SymTerm::Var("k".to_string()),
            ]),
        },
    ];
    model.has_senc = true;
    let rv = replay_symbolic_attack(&model, &sec_witness("tamarin", "sec_s"));
    assert!(
        rv.reexecuted_verified,
        "560 filler Const atoms must NOT starve decrypted secret from intruder knowledge: {rv:?}"
    );
}

#[test]
fn rt_6_16_recv_candidates_prioritizes_non_const_and_raises_cap_to_64() {
    // 25 public constants sort before Fresh/Hash/Tuple in DTerm Ord.
    // Bob receives Alice's non-Const message via RawVar and echoes it back decrypted.
    let mut model = simple_leak_model("RecvRawVarPriority");
    model.public_msgs = (0..25).map(|i| format!("aaa_const_{i:02}")).collect();
    model.has_senc = true;
    model.roles[0].steps = vec![
        RoleStep::FreshNonce {
            var: "s".to_string(),
            is_dh_exp: false,
        },
        RoleStep::Send {
            to_role: "Bob".to_string(),
            msg_var: "m1".to_string(),
            msg: SymTerm::Senc {
                msg: Box::new(SymTerm::Var("s".to_string())),
                key: Box::new(SymTerm::SymKey("k_ab".to_string())),
            },
        },
    ];
    model.roles[1].steps = vec![
        RoleStep::Recv {
            from_role: "Alice".to_string(),
            msg_var: "ct".to_string(),
            expect: RecvExpect::RawVar,
        },
        RoleStep::Bind {
            var: "p".to_string(),
            term: SymTerm::Sdec {
                ct: Box::new(SymTerm::Var("ct".to_string())),
                key: Box::new(SymTerm::SymKey("k_ab".to_string())),
            },
        },
        RoleStep::Send {
            to_role: "Alice".to_string(),
            msg_var: "leak".to_string(),
            msg: SymTerm::Var("p".to_string()),
        },
    ];
    model.shared_keys = vec!["k_ab".to_string()];

    let rv = replay_symbolic_attack(&model, &sec_witness("tamarin", "sec_s"));
    assert!(
        rv.reexecuted_verified,
        "RawVar recv_candidates must prioritize ciphertext ahead of 25 Const atoms: {rv:?}"
    );
}

#[test]
fn rt_6_17_per_schedule_dfs_budget_and_exhaustion_note() {
    // Part 1: Schedule 0 burns its entire 4096-node budget on useless RawVar branches,
    // while Schedule 1 (Alice talking to DishonestI) immediately leaks Bob's `nb`.
    let model_per_sched = SymbolicProtocolModel {
        name: "PerSchedBudget".to_string(),
        safe_name: "PerSchedBudget".to_string(),
        threat: ThreatModel::MaliciousActive,
        roles: vec![
            ProtocolRole {
                name: "Alice".to_string(),
                safe_name: "Alice".to_string(),
                index: 0,
                peer_role: Some("Bob".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "m1".to_string(),
                        expect: RecvExpect::AencSingle {
                            item: RecvPatternItem::BindVar("nb_rx".to_string()),
                        },
                    },
                    RoleStep::Send {
                        to_role: "Bob".to_string(),
                        msg_var: "m2".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Var("nb_rx".to_string())),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Bob".to_string(),
                            }),
                        },
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "d1".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "d2".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "d3".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Recv {
                        from_role: "Bob".to_string(),
                        msg_var: "d4".to_string(),
                        expect: RecvExpect::RawVar,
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
                knows_peer_initially: true,
                steps: vec![
                    RoleStep::FreshNonce {
                        var: "nb".to_string(),
                        is_dh_exp: false,
                    },
                    RoleStep::Send {
                        to_role: "Alice".to_string(),
                        msg_var: "b1".to_string(),
                        msg: SymTerm::Aenc {
                            msg: Box::new(SymTerm::Var("nb".to_string())),
                            pk: Box::new(SymTerm::PubKey {
                                role: "Alice".to_string(),
                            }),
                        },
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "e1".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "e2".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "e3".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                    RoleStep::Recv {
                        from_role: "Alice".to_string(),
                        msg_var: "e4".to_string(),
                        expect: RecvExpect::RawVar,
                    },
                ],
            },
        ],
        shared_keys: Vec::new(),
        session_keys: Vec::new(),
        public_msgs: (0..18).map(|i| format!("c_{i:02}")).collect(),
        obligations: vec![SecurityObligation::Secrecy {
            id: "sec_nb".to_string(),
            role: "Bob".to_string(),
            peer: "Alice".to_string(),
            var: "nb".to_string(),
            is_session_key: false,
        }],
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: true,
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
    };
    let rv_hit = replay_symbolic_attack(&model_per_sched, &sec_witness("tamarin", "sec_nb"));
    assert!(
        rv_hit.reexecuted_verified,
        "Schedule 1 must get a fresh DFS budget even when Schedule 0 exhausts MAX_DFS_NODES: {rv_hit:?}"
    );

    // Part 2: When every schedule hits MAX_DFS_NODES without leaking, failure_reason must state so.
    let mut model_exhaust = simple_leak_model("ExhaustBudget");
    model_exhaust.public_msgs = (0..18).map(|i| format!("c_{i:02}")).collect();
    model_exhaust.roles[0].steps = vec![
        RoleStep::FreshNonce {
            var: "s".to_string(),
            is_dh_exp: false,
        },
        RoleStep::Recv {
            from_role: "Bob".to_string(),
            msg_var: "d1".to_string(),
            expect: RecvExpect::RawVar,
        },
        RoleStep::Recv {
            from_role: "Bob".to_string(),
            msg_var: "d2".to_string(),
            expect: RecvExpect::RawVar,
        },
        RoleStep::Recv {
            from_role: "Bob".to_string(),
            msg_var: "d3".to_string(),
            expect: RecvExpect::RawVar,
        },
        RoleStep::Recv {
            from_role: "Bob".to_string(),
            msg_var: "d4".to_string(),
            expect: RecvExpect::RawVar,
        },
    ];
    model_exhaust.roles[1].steps = Vec::new();
    let rv_exhaust = replay_symbolic_attack(&model_exhaust, &sec_witness("tamarin", "sec_s"));
    assert!(!rv_exhaust.reexecuted_verified);
    let reason = rv_exhaust.failure_reason.unwrap_or_default();
    assert!(
        reason.contains("replay DFS budget exhausted"),
        "expected DFS exhaustion note, got: {reason}"
    );
}

#[test]
fn rt_6_8_xor_cancellation_and_construction() {
    // Case A: Xor(s, pad) alongside non-XOR `pad` => intruder cancels `pad` to recover `s`.
    let mut m_cancel = simple_leak_model("XorCancel");
    m_cancel.has_xor = true;
    m_cancel.fragment = SymbolicFragment::TamarinOnlyXorOrPairing;
    m_cancel.roles[0].steps = vec![
        RoleStep::FreshNonce {
            var: "s".to_string(),
            is_dh_exp: false,
        },
        RoleStep::FreshNonce {
            var: "pad".to_string(),
            is_dh_exp: false,
        },
        RoleStep::Send {
            to_role: "Bob".to_string(),
            msg_var: "m1".to_string(),
            msg: SymTerm::Tuple(vec![
                SymTerm::Xor {
                    lhs: Box::new(SymTerm::Var("s".to_string())),
                    rhs: Box::new(SymTerm::Var("pad".to_string())),
                },
                SymTerm::Var("pad".to_string()),
            ]),
        },
    ];
    let rv_cancel = replay_symbolic_attack(&m_cancel, &sec_witness("tamarin", "sec_s"));
    assert!(
        rv_cancel.reexecuted_verified,
        "XOR cancellation with non-XOR pad must recover secret `s`: {rv_cancel:?}"
    );

    // Case B: Senc(s, Xor(k1, k2)) alongside `k1` and `k2` => intruder constructs Xor(k1, k2) and decrypts `s`.
    let mut m_build = simple_leak_model("XorConstruct");
    m_build.has_xor = true;
    m_build.has_senc = true;
    m_build.fragment = SymbolicFragment::TamarinOnlyXorOrPairing;
    m_build.roles[0].steps = vec![
        RoleStep::FreshNonce {
            var: "s".to_string(),
            is_dh_exp: false,
        },
        RoleStep::FreshNonce {
            var: "k1".to_string(),
            is_dh_exp: false,
        },
        RoleStep::FreshNonce {
            var: "k2".to_string(),
            is_dh_exp: false,
        },
        RoleStep::Send {
            to_role: "Bob".to_string(),
            msg_var: "m1".to_string(),
            msg: SymTerm::Tuple(vec![
                SymTerm::Senc {
                    msg: Box::new(SymTerm::Var("s".to_string())),
                    key: Box::new(SymTerm::Xor {
                        lhs: Box::new(SymTerm::Var("k1".to_string())),
                        rhs: Box::new(SymTerm::Var("k2".to_string())),
                    }),
                },
                SymTerm::Var("k1".to_string()),
                SymTerm::Var("k2".to_string()),
            ]),
        },
    ];
    let rv_build = replay_symbolic_attack(&m_build, &sec_witness("tamarin", "sec_s"));
    assert!(
        rv_build.reexecuted_verified,
        "XOR construction from known k1, k2 must decrypt `s`: {rv_build:?}"
    );
}

#[test]
fn rt_6_11_diff_equiv_intra_tuple_and_nested_equality() {
    let make_model = |name: &str, left: SymTerm, right: SymTerm| SymbolicProtocolModel {
        name: name.to_string(),
        safe_name: name.to_string(),
        threat: ThreatModel::MaliciousActive,
        roles: vec![ProtocolRole {
            name: "Alice".to_string(),
            safe_name: "Alice".to_string(),
            index: 0,
            peer_role: Some("Bob".to_string()),
            uses_own_sk: false,
            uses_peer_pk: false,
            knows_peer_initially: true,
            steps: vec![
                RoleStep::FreshNonce {
                    var: "m0".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::FreshNonce {
                    var: "m1".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::FreshNonce {
                    var: "m2".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::FreshNonce {
                    var: "m3".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::Send {
                    to_role: "Bob".to_string(),
                    msg_var: "out".to_string(),
                    msg: SymTerm::Diff {
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                },
            ],
        }],
        shared_keys: Vec::new(),
        session_keys: Vec::new(),
        public_msgs: Vec::new(),
        obligations: vec![SecurityObligation::DiffEquiv {
            id: "Observational_equivalence".to_string(),
        }],
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: false,
        has_senc: false,
        has_hash: true,
        has_hmac: false,
        has_sign: false,
        has_dh: false,
        has_xor: false,
        has_diff: true,
        has_pairing: false,
        has_unframed_concat: false,
        extra_functions: Vec::new(),
    };

    // `(H(m0), H(m0))` vs `(H(m1), H(m0))` -> MUST distinguish via intra-tuple equality!
    let h = |v: &str| SymTerm::Hash(Box::new(SymTerm::Var(v.to_string())));
    let bad = make_model(
        "IntraTupleEqBad",
        SymTerm::Tuple(vec![h("m0"), h("m0")]),
        SymTerm::Tuple(vec![h("m1"), h("m0")]),
    );
    let rv_bad = replay_symbolic_attack(&bad, &diff_witness());
    assert!(
        rv_bad.reexecuted_verified,
        "intra-tuple equality (H(m0), H(m0)) vs (H(m1), H(m0)) must verify: {rv_bad:?}"
    );
    assert!(rv_bad
        .derived_term
        .as_deref()
        .unwrap_or("")
        .contains("intra-tuple equality"));

    // Nested cross-tuple equality: `((H(m0), a), (H(m0), b))` vs `((H(m1), a), (H(m0), b))`.
    let nested_bad = make_model(
        "NestedTupleEqBad",
        SymTerm::Tuple(vec![
            SymTerm::Tuple(vec![h("m0"), SymTerm::Const("a".to_string())]),
            SymTerm::Tuple(vec![h("m0"), SymTerm::Const("b".to_string())]),
        ]),
        SymTerm::Tuple(vec![
            SymTerm::Tuple(vec![h("m1"), SymTerm::Const("a".to_string())]),
            SymTerm::Tuple(vec![h("m0"), SymTerm::Const("b".to_string())]),
        ]),
    );
    let rv_nested = replay_symbolic_attack(&nested_bad, &diff_witness());
    assert!(
        rv_nested.reexecuted_verified,
        "nested tuple equality must verify: {rv_nested:?}"
    );

    // Control: `(H(m0), H(m1))` vs `(H(m2), H(m3))` -> indistinguishable.
    let ok = make_model(
        "IntraTupleEqOk",
        SymTerm::Tuple(vec![h("m0"), h("m1")]),
        SymTerm::Tuple(vec![h("m2"), h("m3")]),
    );
    let rv_ok = replay_symbolic_attack(&ok, &diff_witness());
    assert!(
        !rv_ok.reexecuted_verified,
        "distinct fresh hashes must NOT falsely verify distinguisher: {rv_ok:?}"
    );
}

#[test]
fn combine_rt_1_7_zero_obligations_never_proved() {
    let mut model = simple_leak_model("ZeroObs");
    model.obligations.clear();
    let res = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report("tamarin", Some("tamarin-prover 1.12.0"), OverallEngineStatus::Proved)),
        Some(base_report("proverif", Some("Proverif 2.05"), OverallEngineStatus::Proved)),
        None,
    );
    assert_eq!(res.verdict, EngineVerdictKind::Unknown);
    assert!(
        res.notes.iter().any(|n| n.contains("protocol has 0 security obligations")),
        "missing zero-obligation note: {:?}",
        res.notes
    );
}

#[test]
fn combine_rt_1_8_and_opus_rt_6_1_and_rt_6_5() {
    let model = simple_leak_model("CombineSafety");

    // 1. Admitted axioms on either engine block PROVED.
    let res_adm = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report("tamarin", Some("1.12.0"), OverallEngineStatus::Proved)),
        Some(base_report(
            "proverif",
            None,
            OverallEngineStatus::Admitted(vec!["axiom cheat".to_string()]),
        )),
        None,
    );
    assert_eq!(res_adm.verdict, EngineVerdictKind::Unknown);

    // 2. Obligation-level Admitted blocks PROVED even if overall was Proved.
    let mut ob_adm_rep = base_report("proverif", None, OverallEngineStatus::Proved);
    ob_adm_rep.obligations.insert(
        "sec_s".to_string(),
        ObligationStatus::Admitted {
            items: vec!["sorryAx".to_string()],
        },
    );
    let res_ob_adm = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report("tamarin", Some("1.12.0"), OverallEngineStatus::Proved)),
        Some(ob_adm_rep),
        None,
    );
    assert_eq!(res_ob_adm.verdict, EngineVerdictKind::Unknown);

    // 3. UnknownInconclusive("sanity-failed") blocks PROVED.
    let res_san_inc = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report("tamarin", Some("1.12.0"), OverallEngineStatus::Proved)),
        Some(base_report(
            "proverif",
            None,
            OverallEngineStatus::UnknownInconclusive("sanity-failed".to_string()),
        )),
        None,
    );
    assert_ne!(res_san_inc.verdict, EngineVerdictKind::Proved);
    assert_eq!(res_san_inc.verdict, EngineVerdictKind::Unknown);

    // 4. ObligationStatus::SanityFail blocks PROVED -> ModelIllformed.
    let mut san_fail_rep = base_report("proverif", None, OverallEngineStatus::UnknownInconclusive("inconclusive".to_string()));
    san_fail_rep.obligations.insert(
        "sanity_done".to_string(),
        ObligationStatus::SanityFail {
            detail: "unreachable".to_string(),
        },
    );
    let res_san_fail = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report("tamarin", Some("1.12.0"), OverallEngineStatus::Proved)),
        Some(san_fail_rep),
        None,
    );
    assert_eq!(res_san_fail.verdict, EngineVerdictKind::ModelIllformed);

    // 5. PROVED + UNKNOWN -> PROVED only lists proving engine; missing version defaults to "unknown" (never "2.05").
    let res_one = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report(
            "tamarin",
            Some("1.12.0"),
            OverallEngineStatus::UnknownNoProof("cannot prove".to_string()),
        )),
        Some(base_report("proverif", None, OverallEngineStatus::Proved)),
        None,
    );
    assert_eq!(res_one.verdict, EngineVerdictKind::Proved);
    let joined = res_one.notes.join("\n");
    assert!(joined.contains("PROVED by proverif (unknown,"));
    assert!(!joined.contains("2.05"), "must not hardcode version 2.05: {joined}");
    assert!(!joined.contains("PROVED by tamarin"));
    assert!(joined.contains("tamarin did NOT prove"));
}

#[test]
fn combine_rt_6_3_rt_6_10_rt_4_1_and_rt_6_4() {
    let model = simple_leak_model("ReplayPrecedence");
    let real_w = sec_witness("tamarin", "sec_s");
    let forged_w = sec_witness("tamarin", "forged_nonexistent_prop");

    // 1. Kimi:RT-6-3 & DS:EXT-GW5-38: verified Burnt beats other engine's ModelIllformed / Unsupported.
    for other_status in [
        OverallEngineStatus::ModelIllformed("syntax error".to_string()),
        OverallEngineStatus::Unsupported("xor unsupported".to_string()),
    ] {
        let res = combine_reports(
            &model,
            "",
            "",
            "",
            Some(base_report(
                "tamarin",
                Some("1.12.0"),
                OverallEngineStatus::CandidateBurnt(vec![real_w.clone()]),
            )),
            Some(base_report("proverif", None, other_status)),
            None,
        );
        assert_eq!(res.verdict, EngineVerdictKind::Burnt);
        assert!(res.replay_verifications.iter().any(|r| r.reexecuted_verified));
    }

    // 2. Kimi:RT-6-10: unverified CandidateBurnt vs Proved -> ReplayFailed (NOT EngineDisagreement).
    let res_rf = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report(
            "tamarin",
            Some("1.12.0"),
            OverallEngineStatus::CandidateBurnt(vec![forged_w.clone()]),
        )),
        Some(base_report("proverif", None, OverallEngineStatus::Proved)),
        None,
    );
    assert_eq!(res_rf.verdict, EngineVerdictKind::ReplayFailed);
    // Opus:RT-6-4: default bundle dir is pid-scoped and mode 0700 on Unix.
    let bundle_dir = res_rf.bug_bundle_dir.expect("replay_failed bundle dir");
    let parent = bundle_dir.parent().expect("bundle parent");
    let expected_parent_name = format!("proofoven_bug_bundles_{}", std::process::id());
    assert_eq!(
        parent.file_name().and_then(|s| s.to_str()),
        Some(expected_parent_name.as_str()),
        "bundle parent must be pid-scoped, got {parent:?}"
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let p_mode = std::fs::metadata(parent).unwrap().permissions().mode() & 0o777;
        let d_mode = std::fs::metadata(&bundle_dir).unwrap().permissions().mode() & 0o777;
        assert_eq!(p_mode, 0o700, "parent dir mode must be 0700, got {p_mode:o}");
        assert_eq!(d_mode, 0o700, "bundle dir mode must be 0700, got {d_mode:o}");
    }
    let _ = std::fs::remove_dir_all(&bundle_dir);

    // Explicit bundle_root with 0755 must also be locked down to 0700.
    let explicit_root: PathBuf =
        std::env::temp_dir().join(format!("proofoven_explicit_root_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&explicit_root);
    std::fs::create_dir_all(&explicit_root).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&explicit_root, std::fs::Permissions::from_mode(0o755)).unwrap();
    }

    // 3. Kimi:RT-6-10: verified CandidateBurnt vs Proved -> EngineDisagreement preserving replay.
    let res_dis = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report(
            "tamarin",
            Some("1.12.0"),
            OverallEngineStatus::CandidateBurnt(vec![real_w.clone()]),
        )),
        Some(base_report("proverif", None, OverallEngineStatus::Proved)),
        Some(&explicit_root),
    );
    assert_eq!(res_dis.verdict, EngineVerdictKind::EngineDisagreement);
    assert!(res_dis
        .replay_verifications
        .iter()
        .any(|r| r.reexecuted_verified));
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let r_mode = std::fs::metadata(&explicit_root).unwrap().permissions().mode() & 0o777;
        assert_eq!(r_mode, 0o700, "explicit bundle_root must be chmod 0700, got {r_mode:o}");
    }
    let _ = std::fs::remove_dir_all(&explicit_root);

    // 4. Kimi:RT-4-1: partial replay failure notes are preserved when another witness verifies.
    let res_partial = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report(
            "tamarin",
            Some("1.12.0"),
            OverallEngineStatus::CandidateBurnt(vec![real_w, forged_w]),
        )),
        None,
        None,
    );
    assert_eq!(res_partial.verdict, EngineVerdictKind::Burnt);
    assert!(
        res_partial
            .notes
            .iter()
            .any(|n| n.contains("forged_nonexistent_prop") && n.contains("replay failed")),
        "failed witness reason must be preserved in notes: {:?}",
        res_partial.notes
    );
}

#[test]
fn replay_trace_mode_projects_dead_diff_to_left_branch() {
    let mut model = simple_leak_model("DeadDiffSec");
    model.has_diff = true;
    model.public_msgs = vec!["k".to_string()];
    model.roles[0].steps.insert(
        0,
        RoleStep::Bind {
            var: "unused".to_string(),
            term: SymTerm::Diff {
                left: Box::new(SymTerm::Const("k".to_string())),
                right: Box::new(SymTerm::Const("k".to_string())),
            },
        },
    );
    let witness = sec_witness("tamarin", "sec_s");
    let rv = replay_symbolic_attack(&model, &witness);
    assert!(
        rv.reexecuted_verified,
        "dead diff(k, k) must project to left branch in trace replay: {:?}",
        rv.failure_reason
    );
}

#[cfg(unix)]
fn write_mock_engine(prefix: &str, body: &str) -> (PathBuf, PathBuf) {
    use std::os::unix::fs::PermissionsExt;
    let seq = MOCK_SEQ.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_gw5_b3e_{prefix}_{}_{nanos}_{seq}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create mock dir");
    let script = dir.join(format!("mock_{prefix}.sh"));
    std::fs::write(&script, body).expect("write mock script");
    let mut perms = std::fs::metadata(&script).expect("stat script").permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&script, perms).expect("chmod script");
    (dir, script)
}

#[cfg(unix)]
fn dead_diff_source_and_ir() -> (proofoven_syntax::SourceFile, proofoven_ir::TypedIr) {
    let src = r#"level L1
protocol DeadDiff
  threat malicious (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      na <-$ Bits(128)
      kp <-$ Bits(128)
      d = diff(kp, kp)
    A -> B: na
"#;
    let ast = parse(src).expect("parse DeadDiff");
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

#[test]
fn m4_combine_reports_unframed_concat_downgrades_proved_keeps_burnt() {
    let mut model = simple_leak_model("UnframedConcat");
    model.has_unframed_concat = true;

    let res_proved = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report(
            "tamarin",
            Some("tamarin-prover 1.12.0"),
            OverallEngineStatus::Proved,
        )),
        Some(base_report(
            "proverif",
            Some("Proverif 2.05"),
            OverallEngineStatus::Proved,
        )),
        None,
    );
    assert_eq!(res_proved.verdict, EngineVerdictKind::Unknown);
    assert!(
        res_proved
            .notes
            .iter()
            .any(|n| n.contains("unframed concatenation")),
        "missing unframed concatenation note: {:?}",
        res_proved.notes
    );

    let res_burnt = combine_reports(
        &model,
        "",
        "",
        "",
        Some(base_report(
            "tamarin",
            Some("tamarin-prover 1.12.0"),
            OverallEngineStatus::CandidateBurnt(vec![sec_witness("tamarin", "sec_s")]),
        )),
        None,
        None,
    );
    assert_eq!(res_burnt.verdict, EngineVerdictKind::Burnt);
    assert!(res_burnt
        .replay_verifications
        .iter()
        .any(|r| r.reexecuted_verified));
}

#[cfg(unix)]
#[test]
fn h2_additive_trace_diff_error_propagation_never_returns_proved() {
    let (ast, ir) = dead_diff_source_and_ir();

    // 1. Tamarin: trace-mode Proved, diff-mode syntax error / non-zero exit -> ModelIllformed.
    let tam_body = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo 'tamarin-prover 1.12.0, (C) test'
  exit 0
fi
last=""
has_diff=0
for a in "$@"; do
  if [ "$a" = "--diff" ]; then has_diff=1; fi
  last="$a"
done
if [ "$has_diff" = "1" ]; then
  echo 'Error: syntax error in diff mode' >&2
  exit 2
fi
echo '/* All wellformedness checks were successful. */'
echo 'summary of summaries:'
echo ''
echo "analyzed: $last"
echo ''
echo '  processing time: 0.01s'
awk '/^lemma / {
  line = $0
  sub(/^lemma[ \t]+/, "", line)
  name = line
  sub(/:.*/, "", name)
  if (index(line, "exists-trace") > 0) {
    print "  " name " (exists-trace): falsified - found trace (1 steps)"
  } else {
    print "  " name " (all-traces): verified (1 steps)"
  }
}' "$last"
exit 0
"#;
    let (tam_dir, tam_script) = write_mock_engine("tam_h2_diff_fail", tam_body);
    let tam_opts = VerifyOptions {
        selection: EngineSelection::Tamarin,
        timeout: Duration::from_secs(5),
        bundle_dir: None,
        tamarin_opts: TamarinRunOptions {
            binary_override: Some(tam_script),
            timeout: Duration::from_secs(5),
            ..Default::default()
        },
        proverif_opts: ProVerifRunOptions::default(),
    };
    let tam_res = verify_symbolic_protocol(&ast, &ir, &tam_opts);
    let _ = std::fs::remove_dir_all(&tam_dir);
    assert_ne!(tam_res.verdict, EngineVerdictKind::Proved);
    assert_eq!(tam_res.verdict, EngineVerdictKind::ModelIllformed);
    let tam_rep = tam_res.tamarin_report.expect("tamarin report");
    assert!(
        !tam_rep.errors.is_empty(),
        "expected diff-mode error recorded in tamarin_report.errors: {tam_rep:?}"
    );

    // 2. ProVerif: trace-mode Proved, diff-mode syntax error / non-zero exit -> ModelIllformed.
    let pv_body = r#"#!/bin/sh
if [ "$1" = "-help" ]; then
  echo 'Proverif 2.05. Custom test'
  exit 0
fi
if grep -q 'choice\[' "$1"; then
  echo 'Error: Syntax error in diff mode.' >&2
  exit 2
fi
echo 'Verification summary:'
echo '--------------------------------------------------------------'
awk '/^query / {
  sub(/^query [^;]*; */, "");
  sub(/\.[ \t\r]*$/, "");
  if (index($0, "attacker(") > 0 || index($0, "inj-event(") == 1) {
    print "Query not (" $0 ") is true."
  } else {
    print "Query not " $0 " is false."
  }
}' "$1"
echo '--------------------------------------------------------------'
exit 0
"#;
    let (pv_dir, pv_script) = write_mock_engine("pv_h2_diff_fail", pv_body);
    let pv_opts = VerifyOptions {
        selection: EngineSelection::ProVerif,
        timeout: Duration::from_secs(5),
        bundle_dir: None,
        tamarin_opts: TamarinRunOptions::default(),
        proverif_opts: ProVerifRunOptions {
            binary_override: Some(pv_script),
            timeout: Duration::from_secs(5),
            ..Default::default()
        },
    };
    let pv_res = verify_symbolic_protocol(&ast, &ir, &pv_opts);
    let _ = std::fs::remove_dir_all(&pv_dir);
    assert_ne!(pv_res.verdict, EngineVerdictKind::Proved);
    assert_eq!(pv_res.verdict, EngineVerdictKind::ModelIllformed);
    let pv_rep = pv_res.proverif_report.expect("proverif report");
    assert!(
        !pv_rep.errors.is_empty(),
        "expected diff-mode error recorded in proverif_report.errors: {pv_rep:?}"
    );
}

#[cfg(unix)]
#[test]
fn low13_additive_merge_more_severe_obligation_and_diagnostics_override_proved() {
    let (ast, ir) = dead_diff_source_and_ir();

    // 1. Tamarin: trace-mode Proved/SanityPass; diff-mode reports ModelIllformed on `sec_a_na`,
    //    SanityFail on sanity lemmas, a warning, an unrecognized line, and omits
    //    `Observational_equivalence` (missing obligation).
    let tam_body = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo 'tamarin-prover 1.12.0, (C) test'
  exit 0
fi
last=""
has_diff=0
for a in "$@"; do
  if [ "$a" = "--diff" ]; then has_diff=1; fi
  last="$a"
done
echo '/* All wellformedness checks were successful. */'
if [ "$has_diff" = "1" ]; then
  echo 'WARNING: wellformedness check failed in diff mode'
fi
echo 'summary of summaries:'
echo ''
echo "analyzed: $last"
echo ''
echo '  processing time: 0.01s'
if [ "$has_diff" = "1" ]; then
  awk '/^lemma / {
    line = $0
    sub(/^lemma[ \t]+/, "", line)
    name = line
    sub(/:.*/, "", name)
    if (name == "sec_a_na") {
      print "  " name " (exists-trace): verified (1 steps)"
    } else if (index(line, "exists-trace") > 0) {
      print "  " name " (exists-trace): falsified - no trace found (1 steps)"
    } else {
      print "  " name " (all-traces): verified (1 steps)"
    }
  }' "$last"
  echo '  mystery_diff_line'
else
  awk '/^lemma / {
    line = $0
    sub(/^lemma[ \t]+/, "", line)
    name = line
    sub(/:.*/, "", name)
    if (index(line, "exists-trace") > 0) {
      print "  " name " (exists-trace): falsified - found trace (1 steps)"
    } else {
      print "  " name " (all-traces): verified (1 steps)"
    }
  }' "$last"
fi
exit 0
"#;
    let (tam_dir, tam_script) = write_mock_engine("tam_low13_sev", tam_body);
    let tam_opts = VerifyOptions {
        selection: EngineSelection::Tamarin,
        timeout: Duration::from_secs(5),
        bundle_dir: None,
        tamarin_opts: TamarinRunOptions {
            binary_override: Some(tam_script),
            timeout: Duration::from_secs(5),
            ..Default::default()
        },
        proverif_opts: ProVerifRunOptions::default(),
    };
    let tam_res = verify_symbolic_protocol(&ast, &ir, &tam_opts);
    let _ = std::fs::remove_dir_all(&tam_dir);
    assert_eq!(tam_res.verdict, EngineVerdictKind::ModelIllformed);
    let tam_rep = tam_res.tamarin_report.expect("tamarin report");
    assert!(
        matches!(
            tam_rep.obligations.get("sec_a_na"),
            Some(ObligationStatus::ModelIllformed { .. })
        ),
        "diff ModelIllformed must override trace Proved on sec_a_na: {:?}",
        tam_rep.obligations
    );
    assert!(
        tam_rep
            .obligations
            .values()
            .any(|s| matches!(s, ObligationStatus::SanityFail { .. })),
        "diff SanityFail must override trace SanityPass: {:?}",
        tam_rep.obligations
    );
    assert!(
        tam_rep
            .warnings
            .iter()
            .any(|w| w.contains("wellformedness check failed in diff mode")),
        "missing merged diff warning: {:?}",
        tam_rep.warnings
    );
    assert!(
        tam_rep
            .unrecognized_lines
            .iter()
            .any(|l| l.contains("mystery_diff_line")),
        "missing merged diff unrecognized line: {:?}",
        tam_rep.unrecognized_lines
    );
    assert!(
        tam_rep
            .missing_obligations
            .iter()
            .any(|m| m == "Observational_equivalence"),
        "missing merged diff missing_obligations: {:?}",
        tam_rep.missing_obligations
    );

    // 2. ProVerif: trace-mode Proved; diff-mode reports Admitted axiom -> Unknown (never Proved).
    let pv_body = r#"#!/bin/sh
if [ "$1" = "-help" ]; then
  echo 'Proverif 2.05. Custom test'
  exit 0
fi
if grep -q 'choice\[' "$1"; then
  echo 'Axiom cheat_diff_axiom'
  echo 'Verification summary:'
  echo '--------------------------------------------------------------'
  echo 'Observational equivalence is true.'
  echo '--------------------------------------------------------------'
  exit 0
fi
echo 'Verification summary:'
echo '--------------------------------------------------------------'
awk '/^query / {
  sub(/^query [^;]*; */, "");
  sub(/\.[ \t\r]*$/, "");
  if (index($0, "attacker(") > 0 || index($0, "inj-event(") == 1) {
    print "Query not (" $0 ") is true."
  } else {
    print "Query not " $0 " is false."
  }
}' "$1"
echo '--------------------------------------------------------------'
exit 0
"#;
    let (pv_dir, pv_script) = write_mock_engine("pv_low13_adm", pv_body);
    let pv_opts = VerifyOptions {
        selection: EngineSelection::ProVerif,
        timeout: Duration::from_secs(5),
        bundle_dir: None,
        tamarin_opts: TamarinRunOptions::default(),
        proverif_opts: ProVerifRunOptions {
            binary_override: Some(pv_script),
            timeout: Duration::from_secs(5),
            ..Default::default()
        },
    };
    let pv_res = verify_symbolic_protocol(&ast, &ir, &pv_opts);
    let _ = std::fs::remove_dir_all(&pv_dir);
    assert_eq!(pv_res.verdict, EngineVerdictKind::Unknown);
    let pv_rep = pv_res.proverif_report.expect("proverif report");
    assert!(
        matches!(pv_rep.overall, OverallEngineStatus::Admitted(_)),
        "diff Admitted must override trace Proved: {:?}",
        pv_rep.overall
    );
}

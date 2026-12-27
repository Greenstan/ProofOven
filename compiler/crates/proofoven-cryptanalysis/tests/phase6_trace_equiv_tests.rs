#![forbid(unsafe_code)]

use std::time::Instant;

use proofoven_cryptanalysis::symbolic_msr::Term;
use proofoven_cryptanalysis::trace_equiv::{
    check_static_equivalence, lower_oven_pair_to_biprocess, lower_oven_to_biprocess,
    reexecute_distinguishing_trace, verify_oven_pair_trace_equiv, verify_oven_trace_equiv,
    verify_trace_equivalence, BiAction, BiProcess, BiTerm, BiThread, DistinguishKind, EquivBudget,
    EquivVerdict, StaticEquivResult,
};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

// ============================================================================
// 1. RFID / Private Authentication Unlinkability (Secure vs. Broken Static Tag)
// ============================================================================

fn build_rfid_unlinkability(randomized: bool) -> BiProcess {
    // Unlinkability game:
    //   Left world:  Session 1 uses tag `id_1`, Session 2 ALSO uses tag `id_1` (same tag twice).
    //   Right world: Session 1 uses tag `id_1`, Session 2 uses tag `id_2` (two distinct tags).
    let id_1 = Term::fresh("tag_id1", 0);
    let id_2 = Term::fresh("tag_id2", 0);
    let k_1 = Term::fresh("tag_k1", 0);
    let k_2 = Term::fresh("tag_k2", 0);

    let tag_s1_id = BiTerm::same(id_1.clone());
    let tag_s2_id = BiTerm::diff(id_1, id_2);
    let tag_s1_k = BiTerm::same(k_1.clone());
    let tag_s2_k = BiTerm::diff(k_1, k_2);

    let make_session = |sid: &str, id_bt: BiTerm, k_bt: BiTerm| {
        if randomized {
            BiThread::new(
                sid,
                vec![
                    BiAction::In {
                        channel: "rf".to_string(),
                        var: "n_reader".to_string(),
                        pattern: None,
                    },
                    BiAction::New {
                        var: "n_tag".to_string(),
                    },
                    BiAction::Out {
                        channel: "rf".to_string(),
                        msg: BiTerm::pair(
                            BiTerm::var("n_tag"),
                            BiTerm::senc(
                                BiTerm::tuple(vec![
                                    id_bt,
                                    BiTerm::var("n_reader"),
                                    BiTerm::var("n_tag"),
                                ]),
                                k_bt,
                            ),
                        ),
                    },
                ],
            )
        } else {
            // Broken RFID: outputs deterministic H(id) without fresh nonce -> linkable across sessions!
            BiThread::new(
                sid,
                vec![
                    BiAction::In {
                        channel: "rf".to_string(),
                        var: "n_reader".to_string(),
                        pattern: None,
                    },
                    BiAction::Out {
                        channel: "rf".to_string(),
                        msg: BiTerm::hash(id_bt),
                    },
                ],
            )
        }
    };

    BiProcess::new(if randomized {
        "RFID_Randomized_Unlinkable"
    } else {
        "RFID_Static_Linkable_Broken"
    })
    .with_public_names(["Reader"])
    .with_threads(vec![
        make_session("TagSession1", tag_s1_id, tag_s1_k),
        make_session("TagSession2", tag_s2_id, tag_s2_k),
    ])
}

#[test]
fn test_01_rfid_unlinkability_secure_vs_broken() {
    let budget = EquivBudget::default();

    let secure = build_rfid_unlinkability(true);
    let v_sec = verify_trace_equivalence(&secure, &budget);
    assert!(
        matches!(v_sec, EquivVerdict::Equivalent { .. }),
        "randomized RFID must be unlinkable (Equivalent), got: {v_sec:?}"
    );

    let broken = build_rfid_unlinkability(false);
    let v_brk = verify_trace_equivalence(&broken, &budget);
    match v_brk {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified, "RFID distinguishing trace must re-execute cleanly");
            assert!(
                matches!(trace.kind, DistinguishKind::StaticEquivalence(_)),
                "expected static-equivalence linkability witness, got: {:?}",
                trace.kind
            );
            assert!(reexecute_distinguishing_trace(&broken, &trace, &budget));
        }
        other => panic!("broken static RFID tag must be Distinguished, got: {other:?}"),
    }
}

// ============================================================================
// 2. Helios / Mixnet Vote Privacy (Shuffled Randomized vs. Ordered/Unshuffled)
// ============================================================================

fn build_helios_mixnet(shuffled_and_randomized: bool) -> BiProcess {
    // Vote privacy game:
    //   Left world:  Alice votes `cand_A`, Bob votes `cand_B`.
    //   Right world: Alice votes `cand_B`, Bob votes `cand_A`.
    let sk_tally = Term::fresh("sk_tally", 0);
    let pk_tally = Term::pk(sk_tally);

    let vote_alice = BiTerm::diff(Term::pub_const("cand_A"), Term::pub_const("cand_B"));
    let vote_bob = BiTerm::diff(Term::pub_const("cand_B"), Term::pub_const("cand_A"));

    let threads = if shuffled_and_randomized {
        // Randomized ballot encryption (fresh coins per ballot) + mixnet outputs shuffled set
        // (same multiset {cand_A, cand_B} in canonical shuffled order on both sides!).
        vec![
            BiThread::new(
                "VoterAlice",
                vec![
                    BiAction::New {
                        var: "r_a".to_string(),
                    },
                    BiAction::Out {
                        channel: "bb".to_string(),
                        msg: BiTerm::aenc(
                            BiTerm::pair(vote_alice, BiTerm::var("r_a")),
                            BiTerm::same(pk_tally.clone()),
                        ),
                    },
                ],
            ),
            BiThread::new(
                "VoterBob",
                vec![
                    BiAction::New {
                        var: "r_b".to_string(),
                    },
                    BiAction::Out {
                        channel: "bb".to_string(),
                        msg: BiTerm::aenc(
                            BiTerm::pair(vote_bob, BiTerm::var("r_b")),
                            BiTerm::same(pk_tally.clone()),
                        ),
                    },
                ],
            ),
            BiThread::new(
                "MixnetTally",
                vec![BiAction::Out {
                    channel: "tally".to_string(),
                    msg: BiTerm::pair(BiTerm::pub_const("cand_A"), BiTerm::pub_const("cand_B")),
                }],
            ),
        ]
    } else {
        // Broken mixnet: publishes unshuffled voter-ordered hashes / deterministic ballots!
        vec![
            BiThread::new(
                "VoterAlice",
                vec![BiAction::Out {
                    channel: "bb".to_string(),
                    msg: BiTerm::hash(vote_alice),
                }],
            ),
            BiThread::new(
                "VoterBob",
                vec![BiAction::Out {
                    channel: "bb".to_string(),
                    msg: BiTerm::hash(vote_bob),
                }],
            ),
        ]
    };

    BiProcess::new(if shuffled_and_randomized {
        "Helios_Mixnet_Private"
    } else {
        "Helios_Unshuffled_Broken"
    })
    .with_public_names(["cand_A", "cand_B", "Alice", "Bob"])
    .with_initial_frame(vec![BiTerm::same(pk_tally)])
    .with_threads(threads)
}

#[test]
fn test_02_helios_mixnet_vote_privacy_secure_vs_broken() {
    let budget = EquivBudget::default();

    let secure = build_helios_mixnet(true);
    let v_sec = verify_trace_equivalence(&secure, &budget);
    assert!(
        matches!(v_sec, EquivVerdict::Equivalent { .. }),
        "shuffled randomized Helios mixnet must preserve vote privacy: {v_sec:?}"
    );

    let broken = build_helios_mixnet(false);
    let v_brk = verify_trace_equivalence(&broken, &budget);
    match v_brk {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified);
            assert!(matches!(trace.kind, DistinguishKind::StaticEquivalence(_)));
        }
        other => panic!("broken unshuffled Helios must be Distinguished, got: {other:?}"),
    }
}

// ============================================================================
// 3. PSI-CA Privacy (Cardinality-Only vs. Leaked Intersection Element)
// ============================================================================

fn build_psica_protocol(leak_element: bool) -> BiProcess {
    // Two server sets of identical intersection cardinality (|S_L ∩ C| == |S_R ∩ C| == 1),
    // differing in WHICH secret element matches: `elem_0` vs `elem_1`.
    let k_prf = Term::fresh("k_prf", 0);
    let secret_elem = BiTerm::diff(Term::pub_const("elem_0"), Term::pub_const("elem_1"));

    let mut actions = vec![
        BiAction::New {
            var: "blind".to_string(),
        },
        // Masked PRF tag (unlinkable because `k_prf` is secret and fresh per-session blinding is used)
        BiAction::Out {
            channel: "net".to_string(),
            msg: BiTerm::pair(
                BiTerm::pub_const("card_1"),
                BiTerm::senc(
                    BiTerm::pair(secret_elem.clone(), BiTerm::var("blind")),
                    BiTerm::same(k_prf),
                ),
            ),
        },
    ];
    if leak_element {
        // Bug: accidentally leaks `H(matched_elem)` alongside cardinality!
        actions.push(BiAction::Out {
            channel: "net".to_string(),
            msg: BiTerm::hash(secret_elem),
        });
    }

    BiProcess::new(if leak_element {
        "PSICA_Leaked_Element_Broken"
    } else {
        "PSICA_Cardinality_Only_Secure"
    })
    .with_public_names(["elem_0", "elem_1", "card_1"])
    .with_threads(vec![BiThread::new("Server", actions)])
}

#[test]
fn test_03_psica_privacy_size_only_vs_leaked_element() {
    let budget = EquivBudget::default();

    let secure = build_psica_protocol(false);
    assert!(matches!(
        verify_trace_equivalence(&secure, &budget),
        EquivVerdict::Equivalent { .. }
    ));

    let broken = build_psica_protocol(true);
    match verify_trace_equivalence(&broken, &budget) {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified);
        }
        other => panic!("PSI-CA with leaked element must be Distinguished, got: {other:?}"),
    }
}

// ============================================================================
// 4. Needham-Schroeder-Lowe Strong Secrecy (NSL Secure vs. NSPK-1978 Broken)
// ============================================================================

fn build_nsl_diff_secrecy(include_responder_id: bool) -> BiProcess {
    // Active attacker Mallory owns `sk_I` and participates in the protocol with Alice!
    // Uses randomized IND-CPA public-key encryption (`aenc(<payload, r_enc>, pk)`), matching
    // ProVerif's standard strong-secrecy model (deterministic PKE fails strong secrecy even for
    // NSL via ciphertext re-encryption test!).
    // Bob generates secret nonce `nb`, and exposes a real-or-random challenge `diff[nb, ~nb_rand]`.
    // In NSPK-1978 (without Bob's id in msg2), Mallory relays Bob's randomized msg2 to Alice,
    // Alice decrypts it and replies `{nb, r_a}_{pkI}`, Mallory decrypts `nb` and distinguishes!
    // In NSL-1995 (msg2 includes `B`), Alice expects `I`, rejects `B`, so Mallory never learns `nb`!
    let sk_a = Term::fresh("skA", 0);
    let sk_b = Term::fresh("skB", 0);
    let sk_i = Term::fresh("skI", 0);
    let pk_a = Term::pk(sk_a.clone());
    let pk_b = Term::pk(sk_b.clone());
    let pk_i = Term::pk(sk_i.clone());
    let nb = Term::fresh("nb", 0);
    let nb_rand = Term::fresh("nb_rand", 0);

    let msg2_bob = if include_responder_id {
        BiTerm::aenc(
            BiTerm::pair(
                BiTerm::pair(
                    BiTerm::var("na_b"),
                    BiTerm::pair(BiTerm::same(nb.clone()), BiTerm::pub_const("B")),
                ),
                BiTerm::var("r_b"),
            ),
            BiTerm::same(pk_a.clone()),
        )
    } else {
        BiTerm::aenc(
            BiTerm::pair(
                BiTerm::pair(BiTerm::var("na_b"), BiTerm::same(nb.clone())),
                BiTerm::var("r_b"),
            ),
            BiTerm::same(pk_a.clone()),
        )
    };

    let msg2_alice_pat = if include_responder_id {
        BiTerm::aenc(
            BiTerm::pair(
                BiTerm::pair(
                    BiTerm::var("na"),
                    BiTerm::pair(BiTerm::var("nb_rec"), BiTerm::pub_const("I")),
                ),
                BiTerm::var("r_b_rec"),
            ),
            BiTerm::same(pk_a.clone()),
        )
    } else {
        BiTerm::aenc(
            BiTerm::pair(
                BiTerm::pair(BiTerm::var("na"), BiTerm::var("nb_rec")),
                BiTerm::var("r_b_rec"),
            ),
            BiTerm::same(pk_a.clone()),
        )
    };

    // Alice initiates a session with Mallory (`I`):
    let alice = BiThread::new(
        "Alice",
        vec![
            BiAction::New {
                var: "na".to_string(),
            },
            BiAction::Out {
                channel: "net".to_string(),
                msg: BiTerm::aenc(
                    BiTerm::pair(BiTerm::var("na"), BiTerm::pub_const("A")),
                    BiTerm::same(pk_i.clone()),
                ),
            },
            BiAction::In {
                channel: "net".to_string(),
                var: "m2".to_string(),
                pattern: Some(msg2_alice_pat),
            },
            BiAction::Out {
                channel: "net".to_string(),
                msg: BiTerm::aenc(BiTerm::var("nb_rec"), BiTerm::same(pk_i.clone())),
            },
        ],
    );

    // Bob responds to Alice (`A`) with randomized PKE and exposes real-or-random challenge on `nb`:
    let bob = BiThread::new(
        "Bob",
        vec![
            BiAction::In {
                channel: "net".to_string(),
                var: "m1".to_string(),
                pattern: Some(BiTerm::aenc(
                    BiTerm::pair(BiTerm::var("na_b"), BiTerm::pub_const("A")),
                    BiTerm::same(pk_b.clone()),
                )),
            },
            BiAction::New {
                var: "r_b".to_string(),
            },
            BiAction::Out {
                channel: "net".to_string(),
                msg: msg2_bob,
            },
            BiAction::Out {
                channel: "challenge".to_string(),
                msg: BiTerm::diff(nb, nb_rand),
            },
        ],
    );

    BiProcess::new(if include_responder_id {
        "NSL_1995_Strong_Secrecy"
    } else {
        "NSPK_1978_MITM_Broken"
    })
    .with_public_names(["A", "B", "I"])
    // Mallory knows all public keys plus her own secret key `sk_I`!
    .with_initial_frame(vec![
        BiTerm::same(pk_a),
        BiTerm::same(pk_b),
        BiTerm::same(pk_i),
        BiTerm::same(sk_i),
    ])
    .with_threads(vec![alice, bob])
}

#[test]
fn test_04_nsl_1995_vs_nspk_1978_trace_equivalence() {
    let budget = EquivBudget::default();

    let nsl = build_nsl_diff_secrecy(true);
    let v_nsl = verify_trace_equivalence(&nsl, &budget);
    assert!(
        matches!(v_nsl, EquivVerdict::Equivalent { .. }),
        "NSL-1995 must satisfy strong secrecy of nb (Equivalent), got: {v_nsl:?}"
    );

    let nspk = build_nsl_diff_secrecy(false);
    match verify_trace_equivalence(&nspk, &budget) {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified, "NSPK-1978 MITM trace must re-execute cleanly");
            assert!(
                !trace.steps.is_empty(),
                "NSPK-1978 MITM must contain concrete relay steps"
            );
        }
        other => panic!("NSPK-1978 must be Distinguished via Lowe's MITM, got: {other:?}"),
    }
}

// ============================================================================
// 5. TLS 1.3 Handshake Key Indistinguishability (Secure DH vs. Leaked Ephemeral)
// ============================================================================

fn build_tls13_key_indist(leak_ephemeral_exp: bool) -> BiProcess {
    let x = Term::fresh("eph_x", 0);
    let y = Term::fresh("eph_y", 0);
    let sk_s = Term::fresh("sk_server", 0);
    let pk_s = Term::pk(sk_s.clone());
    let k_rand = Term::fresh("k_rand", 0);

    let gx = Term::dh_exp(Term::generator(), x.clone());
    let gy = Term::dh_exp(Term::generator(), y.clone());
    let shared_dh = Term::dh_exp(gy.clone(), x.clone()).normalize(); // == exp(gx, y) by DH commutativity!
    let k_sess = Term::kdf(vec![shared_dh, Term::pub_const("tls13_finished")]);

    let mut server_acts = vec![
        BiAction::Out {
            channel: "tls".to_string(),
            msg: BiTerm::pair(
                BiTerm::same(gy.clone()),
                BiTerm::sign(
                    BiTerm::pair(BiTerm::same(gx.clone()), BiTerm::same(gy)),
                    BiTerm::same(sk_s),
                ),
            ),
        },
        // Real-or-random session key challenge:
        BiAction::Out {
            channel: "challenge".to_string(),
            msg: BiTerm::diff(k_sess, k_rand),
        },
    ];
    if leak_ephemeral_exp {
        // Bug: side-channel or debug log leaks server's ephemeral DH exponent `y`!
        server_acts.push(BiAction::Out {
            channel: "leak".to_string(),
            msg: BiTerm::same(y),
        });
    }

    BiProcess::new(if leak_ephemeral_exp {
        "TLS13_Leaked_Ephemeral_Broken"
    } else {
        "TLS13_Handshake_Key_Indist"
    })
    .with_public_names(["tls13_finished", "g"])
    .with_initial_frame(vec![BiTerm::same(pk_s)])
    .with_threads(vec![
        BiThread::new(
            "Client",
            vec![BiAction::Out {
                channel: "tls".to_string(),
                msg: BiTerm::same(gx),
            }],
        ),
        BiThread::new("Server", server_acts),
    ])
}

#[test]
fn test_05_tls13_handshake_key_indistinguishability() {
    let budget = EquivBudget::default();

    let secure = build_tls13_key_indist(false);
    assert!(matches!(
        verify_trace_equivalence(&secure, &budget),
        EquivVerdict::Equivalent { .. }
    ));

    let broken = build_tls13_key_indist(true);
    match verify_trace_equivalence(&broken, &budget) {
        EquivVerdict::Distinguished(trace) => {
            assert!(
                trace.reexecuted_verified,
                "TLS 1.3 DH-commutativity key distinguisher must re-execute cleanly"
            );
        }
        other => panic!("TLS 1.3 with leaked ephemeral exponent must be Distinguished: {other:?}"),
    }
}

// ============================================================================
// 6. Signal Double Ratchet PCS Unlinkability (Fresh DH Heal vs. Stale Chain)
// ============================================================================

fn build_double_ratchet_pcs(refresh_dh: bool) -> BiProcess {
    // Epoch 1 state `ck_1` is compromised (leaked to attacker).
    // Epoch 2 either performs a fresh DH ratchet (`kdf(ck_1, g^(a2*b2))`) -> PCS holds!
    // or skips DH ratchet (`kdf(ck_1, "epoch2")`) -> attacker recomputes epoch 2 key!
    let ck_1 = Term::fresh("ck_1", 0);
    let a2 = Term::fresh("a2", 0);
    let b2 = Term::fresh("b2", 0);
    let k_rand = Term::fresh("k_rand", 0);

    let ga2 = Term::dh_exp(Term::generator(), a2.clone());
    let gb2 = Term::dh_exp(Term::generator(), b2.clone());
    let healed_key = if refresh_dh {
        Term::kdf(vec![
            ck_1.clone(),
            Term::dh_exp(gb2.clone(), a2).normalize(),
        ])
    } else {
        Term::kdf(vec![ck_1.clone(), Term::pub_const("epoch2")])
    };

    BiProcess::new(if refresh_dh {
        "Signal_DoubleRatchet_PCS_Secure"
    } else {
        "Signal_DoubleRatchet_NoHeal_Broken"
    })
    .with_public_names(["epoch2", "g"])
    .with_initial_frame(vec![
        BiTerm::same(ck_1), // Compromise of epoch 1 chain key!
        BiTerm::same(ga2),
        BiTerm::same(gb2),
    ])
    .with_threads(vec![BiThread::new(
        "Epoch2",
        vec![BiAction::Out {
            channel: "challenge".to_string(),
            msg: BiTerm::diff(healed_key, k_rand),
        }],
    )])
}

#[test]
fn test_06_signal_double_ratchet_pcs_unlinkability() {
    let budget = EquivBudget::default();

    let secure = build_double_ratchet_pcs(true);
    assert!(matches!(
        verify_trace_equivalence(&secure, &budget),
        EquivVerdict::Equivalent { .. }
    ));

    let broken = build_double_ratchet_pcs(false);
    match verify_trace_equivalence(&broken, &budget) {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified);
        }
        other => panic!("broken Double Ratchet without DH refresh must be Distinguished: {other:?}"),
    }
}

// ============================================================================
// 7. Strong Secrecy of Ephemeral Keys + XOR Cancellation + Bilinear Pairings
// ============================================================================

#[test]
fn test_07_strong_secrecy_xor_and_bilinear_pairing_theories() {
    let budget = EquivBudget::default();

    // (a) One-Time Pad: fresh key per message -> Equivalent; reused XOR key -> Distinguished!
    let k1 = Term::fresh("otp_k1", 0);
    let k2 = Term::fresh("otp_k2", 0);
    let otp_secure = BiProcess::new("OTP_Fresh_Key")
        .with_public_names(["m0", "m1"])
        .with_threads(vec![BiThread::new(
            "Sender",
            vec![
                BiAction::Out {
                    channel: "c".to_string(),
                    msg: BiTerm::same(Term::xor(Term::pub_const("m0"), k1)),
                },
                BiAction::Out {
                    channel: "c".to_string(),
                    msg: BiTerm::diff(
                        Term::xor(Term::pub_const("m0"), k2.clone()),
                        Term::xor(Term::pub_const("m1"), k2),
                    ),
                },
            ],
        )]);
    assert!(matches!(
        verify_trace_equivalence(&otp_secure, &budget),
        EquivVerdict::Equivalent { .. }
    ));

    let k_reused = Term::fresh("otp_reused", 0);
    let otp_broken = BiProcess::new("OTP_Key_Reuse_Broken")
        .with_public_names(["m0", "m1"])
        .with_threads(vec![BiThread::new(
            "Sender",
            vec![
                BiAction::Out {
                    channel: "c".to_string(),
                    msg: BiTerm::same(Term::xor(Term::pub_const("m0"), k_reused.clone())),
                },
                BiAction::Out {
                    channel: "c".to_string(),
                    msg: BiTerm::diff(
                        Term::xor(Term::pub_const("m0"), k_reused.clone()),
                        Term::xor(Term::pub_const("m1"), k_reused),
                    ),
                },
            ],
        )]);
    match verify_trace_equivalence(&otp_broken, &budget) {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified);
        }
        other => panic!("reused OTP XOR key must be Distinguished via XOR cancellation: {other:?}"),
    }

    // (b) Bilinear pairing DDH test: `(g^a, g^b, g^(ab))` vs `(g^a, g^b, g^c)`.
    //     Without pairings: statically equivalent (DDH holds in generic group).
    //     With bilinear pairing `pair_e`: Distinguished because `pair_e(g^a, g^b) == pair_e(g, g^(ab))`!
    let a = Term::fresh("a", 0);
    let b = Term::fresh("b", 0);
    let c = Term::fresh("c", 0);
    let ga = Term::dh_exp(Term::generator(), a.clone());
    let gb = Term::dh_exp(Term::generator(), b.clone());
    let gab = Term::dh_exp(ga.clone(), b).normalize();
    let gc = Term::dh_exp(Term::generator(), c);

    let left_ddh = vec![ga.clone(), gb.clone(), gab];
    let right_ddh = vec![ga, gb, gc];
    assert!(
        matches!(
            check_static_equivalence(&left_ddh, &right_ddh, &[], false, 128, 128),
            StaticEquivResult::Equivalent { .. }
        ),
        "DDH tuple must be statically equivalent without bilinear pairings"
    );
    match check_static_equivalence(&left_ddh, &right_ddh, &[], true, 128, 128) {
        StaticEquivResult::Distinguished(w) => {
            assert!(w.reexecuted_verified);
        }
        other => panic!("DDH tuple MUST be distinguished when bilinear pairings are enabled: {other:?}"),
    }
}

// ============================================================================
// 8. POR Soundness Differential Test (POR-on == POR-off 100% Agreement!)
// ============================================================================

#[test]
fn test_08_por_soundness_differential_por_on_vs_por_off() {
    let cases: Vec<(&str, BiProcess, bool)> = vec![
        ("RFID_Secure", build_rfid_unlinkability(true), true),
        ("RFID_Broken", build_rfid_unlinkability(false), false),
        ("Helios_Secure", build_helios_mixnet(true), true),
        ("Helios_Broken", build_helios_mixnet(false), false),
        ("PSICA_Secure", build_psica_protocol(false), true),
        ("PSICA_Broken", build_psica_protocol(true), false),
        ("TLS13_Secure", build_tls13_key_indist(false), true),
        ("TLS13_Broken", build_tls13_key_indist(true), false),
        ("NSL_Secure", build_nsl_diff_secrecy(true), true),
        ("NSPK_Broken", build_nsl_diff_secrecy(false), false),
    ];

    let budget_por = EquivBudget {
        use_por: true,
        max_nodes: 4_000,
        ..EquivBudget::default()
    };
    let budget_nopor = EquivBudget {
        use_por: false,
        max_nodes: 4_000,
        ..EquivBudget::default()
    };

    let mut observed_por_savings = false;
    for (label, bp, expect_equiv) in &cases {
        let v_on = verify_trace_equivalence(bp, &budget_por);
        let v_off = verify_trace_equivalence(bp, &budget_nopor);

        let on_eq = matches!(v_on, EquivVerdict::Equivalent { .. });
        let off_eq = matches!(v_off, EquivVerdict::Equivalent { .. });
        let on_dist = matches!(v_on, EquivVerdict::Distinguished(_));
        let off_dist = matches!(v_off, EquivVerdict::Distinguished(_));

        assert_eq!(
            on_eq, *expect_equiv,
            "{label}: POR-on verdict mismatch (got {v_on:?})"
        );
        assert_eq!(
            on_eq, off_eq,
            "{label}: POR-on ({v_on:?}) disagreed with POR-off ({v_off:?})"
        );
        assert_eq!(
            on_dist, off_dist,
            "{label}: POR-on distinguished disagreed with POR-off"
        );

        if let (
            EquivVerdict::Equivalent {
                nodes_explored: n_on,
                states_pruned_por: pruned,
                ..
            },
            EquivVerdict::Equivalent {
                nodes_explored: n_off,
                ..
            },
        ) = (&v_on, &v_off)
        {
            assert!(
                n_on <= n_off,
                "{label}: POR-on ({n_on}) should explore <= POR-off ({n_off}) nodes"
            );
            if *pruned > 0 && n_on < n_off {
                observed_por_savings = true;
            }
        }
    }

    assert!(
        observed_por_savings,
        "POR must strictly reduce explored nodes on multi-thread protocols"
    );
}

// ============================================================================
// 9. Budget Ceiling & Cyclic-Term Stress Tests (Zero OOM / Zero Panic)
// ============================================================================

#[test]
fn test_09_budget_ceiling_and_cyclic_term_stress() {
    // (a) Tight max_nodes budget cleanly returns `Inconclusive`.
    let rfid = build_rfid_unlinkability(true);
    let tight = EquivBudget {
        max_nodes: 2,
        ..EquivBudget::default()
    };
    match verify_trace_equivalence(&rfid, &tight) {
        EquivVerdict::Inconclusive {
            reason,
            nodes_explored,
        } => {
            assert!(reason.contains("max_nodes"), "unexpected reason: {reason}");
            assert!(nodes_explored <= 2);
        }
        other => panic!("expected Inconclusive on tight max_nodes=2, got: {other:?}"),
    }

    // (b) Exponential / cyclic self-nesting term stress: `x = <x, x>` repeated 24 times
    //     would create 2^24 = 16M nodes if unchecked. Must hit `max_term_size` cleanly in < 10 ms!
    let t0 = Instant::now();
    let mut actions = vec![BiAction::New {
        var: "x".to_string(),
    }];
    for _ in 0..24 {
        actions.push(BiAction::Let {
            var: "x".to_string(),
            expr: BiTerm::pair(BiTerm::var("x"), BiTerm::var("x")),
        });
    }
    actions.push(BiAction::Out {
        channel: "net".to_string(),
        msg: BiTerm::var("x"),
    });
    let cyclic_stress = BiProcess::new("Exponential_Nesting_Stress")
        .with_threads(vec![BiThread::new("Blowup", actions)]);

    let safe_budget = EquivBudget {
        max_term_size: 128,
        max_nodes: 1_000,
        ..EquivBudget::default()
    };
    match verify_trace_equivalence(&cyclic_stress, &safe_budget) {
        EquivVerdict::Inconclusive { reason, .. } => {
            assert!(
                reason.contains("size") || reason.contains("depth"),
                "expected term size/depth guard reason, got: {reason}"
            );
        }
        other => panic!("expected Inconclusive on exponential term stress, got: {other:?}"),
    }
    assert!(
        t0.elapsed().as_millis() < 200,
        "cyclic/exponential stress guard must terminate instantaneously"
    );
}

// ============================================================================
// 10. CCSA Shared `.oven` Protocol IR Lowering (Single `diff(...)` & Paired)
// ============================================================================

#[test]
fn test_10_ccsa_oven_lowering_single_diff_and_paired_protocols() {
    // (a) Single `.oven` file containing a protocol with `diff(L, R)` expressions:
    let oven_src = r#"
level L1

protocol SecureEncDiff:
  round 1:
    Alice:
      k <-$ Z_q
      r <-$ Z_q
      ct = senc(diff((m0, r), (m1, r)), k)
    Alice -> Bob: ct

protocol BrokenHashDiff:
  round 1:
    Alice:
      tag = H(diff(m0, m1))
    Alice -> Bob: tag
"#;
    let ast = parse(oven_src).expect("parse `.oven` diff protocols");
    let ir = lower_and_check(ast).ir;

    let ccsa_models = lower_oven_to_biprocess(&ir).expect("CCSA lowering must succeed");
    assert_eq!(ccsa_models.len(), 2);
    // Verify BOTH symbolic trace-equivalence (`biprocess`) AND MSR (`msr_models`) are populated
    // from the exact same `.oven` IR!
    for m in &ccsa_models {
        assert_eq!(m.diff_sites, 1, "{} must detect 1 diff(...) site", m.protocol_name);
        assert!(
            !m.msr_models.is_empty(),
            "{} must also carry lowered MSR model in CCSA bridge",
            m.protocol_name
        );
    }

    let verdicts = verify_oven_trace_equiv(&ir, &EquivBudget::default())
        .expect("verify_oven_trace_equiv");
    assert_eq!(verdicts.len(), 2);
    assert_eq!(verdicts[0].0, "SecureEncDiff");
    assert!(
        matches!(verdicts[0].1, EquivVerdict::Equivalent { .. }),
        "SecureEncDiff `.oven` protocol must be Equivalent, got: {:?}",
        verdicts[0].1
    );
    assert_eq!(verdicts[1].0, "BrokenHashDiff");
    match &verdicts[1].1 {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified);
        }
        other => panic!("BrokenHashDiff `.oven` protocol must be Distinguished, got: {other:?}"),
    }

    // (b) Paired `.oven` protocols (Real vs. Ideal) in one `.oven` file:
    let paired_oven_src = r#"
level L1

protocol RealCipher:
  round 1:
    Sender:
      k <-$ Z_q
      msg = senc(m0, k)
    Sender -> Receiver: msg

protocol IdealCipher:
  round 1:
    Sender:
      k <-$ Z_q
      msg = senc(m1, k)
    Sender -> Receiver: msg

protocol LeakyReal:
  round 1:
    Sender:
      msg = H(m0)
    Sender -> Receiver: msg

protocol LeakyIdeal:
  round 1:
    Sender:
      msg = H(m1)
    Sender -> Receiver: msg
"#;
    let ast2 = parse(paired_oven_src).expect("parse paired `.oven` protocols");
    let ir2 = lower_and_check(ast2).ir;

    let paired_model = lower_oven_pair_to_biprocess(&ir2, "RealCipher", "IdealCipher")
        .expect("lower paired Real/Ideal");
    assert_eq!(paired_model.msr_models.len(), 2);
    assert!(paired_model.diff_sites >= 1);

    let v_sec_pair =
        verify_oven_pair_trace_equiv(&ir2, "RealCipher", "IdealCipher", &EquivBudget::default())
            .expect("verify RealCipher vs IdealCipher");
    assert!(
        matches!(v_sec_pair, EquivVerdict::Equivalent { .. }),
        "RealCipher vs IdealCipher must be Equivalent, got: {v_sec_pair:?}"
    );

    let v_brk_pair =
        verify_oven_pair_trace_equiv(&ir2, "LeakyReal", "LeakyIdeal", &EquivBudget::default())
            .expect("verify LeakyReal vs LeakyIdeal");
    match v_brk_pair {
        EquivVerdict::Distinguished(trace) => {
            assert!(trace.reexecuted_verified);
        }
        other => panic!("LeakyReal vs LeakyIdeal must be Distinguished, got: {other:?}"),
    }
}

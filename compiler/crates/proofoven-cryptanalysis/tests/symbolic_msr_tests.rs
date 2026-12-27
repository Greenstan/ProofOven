#![forbid(unsafe_code)]

use std::time::Instant;

use proofoven_cryptanalysis::symbolic_msr::{
    analyze_ir_symbolic, apply_subst, attacker_can_derive, close_intruder_knowledge,
    lower_ir_to_msr_models, unify, unify_equational, verify_horn_secrecy, verify_msr_protocol,
    HornBudget, HornClause, HornFact, MsrBudget, MsrFact, MsrInitialState, MsrRule, MsrVerdict,
    SymbolicVerdict, Term, TraceProperty,
};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;
use std::collections::BTreeSet;

fn build_nspk_model(include_responder_id_in_msg2: bool) -> (MsrInitialState, Vec<MsrRule>) {
    let a = Term::pub_const("A");
    let b = Term::pub_const("B");
    let i = Term::pub_const("I");

    let sk_a = Term::fresh("skA", 0);
    let sk_b = Term::fresh("skB", 0);
    let sk_i = Term::fresh("skI", 0);

    let pk_a = Term::pk(sk_a.clone());
    let pk_b = Term::pk(sk_b.clone());
    let pk_i = Term::pk(sk_i.clone());

    let initial = MsrInitialState {
        linear_facts: vec![
            MsrFact::linear("InitReady", vec![a.clone()]),
            MsrFact::linear("RespReady", vec![b.clone()]),
        ],
        persist_facts: vec![
            MsrFact::persist("Ltk", vec![a.clone(), sk_a.clone()]),
            MsrFact::persist("Ltk", vec![b.clone(), sk_b.clone()]),
            MsrFact::persist("Ltk", vec![i.clone(), sk_i.clone()]),
            MsrFact::persist("Pk", vec![a.clone(), pk_a.clone()]),
            MsrFact::persist("Pk", vec![b.clone(), pk_b.clone()]),
            MsrFact::persist("Pk", vec![i.clone(), pk_i.clone()]),
            MsrFact::persist("Honest", vec![a.clone()]),
            MsrFact::persist("Honest", vec![b.clone()]),
        ],
        // Mallory (I) is a legitimate network participant who knows her own secret key `skI`
        initial_knowledge: vec![a, b, i, pk_a, pk_b, pk_i, sk_i],
    };

    let v_a = Term::var("A");
    let v_b = Term::var("B");
    let v_p = Term::var("P");
    let v_x = Term::var("X");
    let v_na = Term::var("na");
    let v_nb = Term::var("nb");
    let v_ska = Term::var("skA");
    let v_skb = Term::var("skB");
    let v_pkp = Term::var("pkP");
    let v_pkx = Term::var("pkX");

    // Msg 2 payload: NSPK (1978) = <na, nb>; NSL (1995) = <na, <nb, B>>
    let msg2_resp = if include_responder_id_in_msg2 {
        Term::pair(v_na.clone(), Term::pair(v_nb.clone(), v_b.clone()))
    } else {
        Term::pair(v_na.clone(), v_nb.clone())
    };
    let msg2_init = if include_responder_id_in_msg2 {
        Term::pair(v_na.clone(), Term::pair(v_nb.clone(), v_p.clone()))
    } else {
        Term::pair(v_na.clone(), v_nb.clone())
    };

    let rules = vec![
        // A_1: Alice initiates with peer P (either honest B or dishonest I)
        MsrRule::new(
            "A_1",
            vec![
                MsrFact::linear("InitReady", vec![v_a.clone()]),
                MsrFact::persist("Pk", vec![v_p.clone(), v_pkp.clone()]),
                MsrFact::fr(v_na.clone()),
            ],
            vec![],
            vec![
                MsrFact::linear("A_Wait", vec![v_a.clone(), v_p.clone(), v_na.clone()]),
                MsrFact::out(Term::aenc(Term::pair(v_na.clone(), v_a.clone()), v_pkp.clone())),
            ],
        ),
        // B_1: Bob receives {na, X}_{pkB}, generates nb, replies with msg2 to pkX
        MsrRule::new(
            "B_1",
            vec![
                MsrFact::linear("RespReady", vec![v_b.clone()]),
                MsrFact::persist("Ltk", vec![v_b.clone(), v_skb.clone()]),
                MsrFact::persist("Pk", vec![v_x.clone(), v_pkx.clone()]),
                MsrFact::inp(Term::aenc(
                    Term::pair(v_na.clone(), v_x.clone()),
                    Term::pk(v_skb.clone()),
                )),
                MsrFact::fr(v_nb.clone()),
            ],
            vec![MsrFact::action(
                "Running",
                vec![v_b.clone(), v_x.clone(), v_nb.clone()],
            )],
            vec![
                MsrFact::linear(
                    "B_Wait",
                    vec![v_b.clone(), v_x.clone(), v_na.clone(), v_nb.clone()],
                ),
                MsrFact::out(Term::aenc(msg2_resp, v_pkx)),
            ],
        ),
        // A_2: Alice receives msg2, emits Running(A, P, nb), returns {nb}_{pkP}
        MsrRule::new(
            "A_2",
            vec![
                MsrFact::linear("A_Wait", vec![v_a.clone(), v_p.clone(), v_na.clone()]),
                MsrFact::persist("Ltk", vec![v_a.clone(), v_ska.clone()]),
                MsrFact::persist("Pk", vec![v_p.clone(), v_pkp.clone()]),
                MsrFact::inp(Term::aenc(msg2_init, Term::pk(v_ska))),
            ],
            vec![MsrFact::action(
                "Running",
                vec![v_a.clone(), v_p.clone(), v_nb.clone()],
            )],
            vec![MsrFact::out(Term::aenc(v_nb.clone(), v_pkp))],
        ),
        // B_2: Bob receives {nb}_{pkB}; if claimed initiator X is Honest, commits & asserts Secret(nb)
        MsrRule::new(
            "B_2",
            vec![
                MsrFact::linear(
                    "B_Wait",
                    vec![v_b.clone(), v_x.clone(), v_na, v_nb.clone()],
                ),
                MsrFact::persist("Ltk", vec![v_b.clone(), v_skb.clone()]),
                MsrFact::persist("Honest", vec![v_x.clone()]),
                MsrFact::inp(Term::aenc(v_nb.clone(), Term::pk(v_skb))),
            ],
            vec![
                MsrFact::action("Commit", vec![v_b, v_x, v_nb.clone()]),
                MsrFact::action("Secret", vec![v_nb]),
            ],
            vec![],
        ),
    ];

    (initial, rules)
}

// ============================================================================
// Test 1: Needham–Schroeder Public Key (1978) -> AttackFound (Lowe's MITM!)
// ============================================================================

#[test]
fn test_01_nspk_1978_catches_lowes_mitm_attack() {
    let t0 = Instant::now();
    let (initial, rules) = build_nspk_model(false);
    let budget = MsrBudget::default();

    let secrecy_verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::Secrecy {
            label: "Secret".to_string(),
            allow_compromise_before_heal: false,
        }],
        &budget,
    );
    match &secrecy_verdict {
        MsrVerdict::AttackFound {
            steps,
            property_violated,
            attacker_knowledge_witness,
        } => {
            assert!(property_violated.contains("Secrecy"));
            assert_eq!(steps.len(), 4, "Lowe's MITM takes exactly 4 rule firings: A_1 -> B_1 -> A_2 -> B_2");
            let rule_seq: Vec<&str> = steps.iter().map(|s| s.rule_name.as_str()).collect();
            assert_eq!(rule_seq, vec!["A_1", "B_1", "A_2", "B_2"]);
            assert!(attacker_knowledge_witness.is_some());
        }
        other => panic!("expected Lowe's MITM AttackFound on NSPK-1978, got: {other:?}"),
    }

    let agreement_verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::InjectiveAgreement {
            commit_event: "Commit".to_string(),
            running_event: "Running".to_string(),
        }],
        &budget,
    );
    assert!(
        matches!(agreement_verdict, MsrVerdict::AttackFound { .. }),
        "NSPK-1978 must also violate InjectiveAgreement (Alice ran with I, Bob committed to A): {agreement_verdict:?}"
    );
    eprintln!("[Test 1] NSPK-1978 Lowe MITM caught in {:?}", t0.elapsed());
}

// ============================================================================
// Test 2: Needham–Schroeder–Lowe (1995) -> Verified (Secrecy + Injective Agreement!)
// ============================================================================

#[test]
fn test_02_nsl_1995_verified_secrecy_and_injective_agreement() {
    let t0 = Instant::now();
    let (initial, rules) = build_nspk_model(true);
    let budget = MsrBudget::default();

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[
            TraceProperty::Secrecy {
                label: "Secret".to_string(),
                allow_compromise_before_heal: false,
            },
            TraceProperty::InjectiveAgreement {
                commit_event: "Commit".to_string(),
                running_event: "Running".to_string(),
            },
        ],
        &budget,
    );
    match verdict {
        MsrVerdict::Verified {
            states_explored,
            max_depth_reached,
        } => {
            assert!(states_explored > 0);
            assert!(max_depth_reached >= 4);
            eprintln!(
                "[Test 2] NSL-1995 verified ({states_explored} states, depth {max_depth_reached}) in {:?}",
                t0.elapsed()
            );
        }
        other => panic!("expected NSL-1995 to be Verified, got: {other:?}"),
    }
}

// ============================================================================
// Test 3: Symmetric Needham–Schroeder -> AttackFound (Denning–Sacco Stale-Key Replay!)
// ============================================================================

#[test]
fn test_03_symmetric_needham_schroeder_catches_denning_sacco_replay() {
    let t0 = Instant::now();
    let a = Term::pub_const("A");
    let b = Term::pub_const("B");
    let k_bs = Term::fresh("kBS", 0);
    let k_ab_old = Term::fresh("kAB_old", 0);

    // Session 1 already completed in the past: ticket T = senc(<kAB_old, A>, kBS) was sent on wire,
    // and old session key kAB_old was later compromised (Denning–Sacco threat model).
    let stale_ticket = Term::senc(Term::pair(k_ab_old.clone(), a.clone()), k_bs.clone());

    let initial = MsrInitialState {
        linear_facts: vec![
            // Honest Alice only ran ONCE (in the past session 1), never initiates session 2.
            MsrFact::linear("OldSessionDone", vec![a.clone(), b.clone(), k_ab_old.clone()]),
            // Bob is ready to accept a new session (with no timestamp/freshness check on ticket)
            MsrFact::linear("BobReady", vec![b.clone()]),
            MsrFact::linear("BobReady", vec![b.clone()]),
        ],
        persist_facts: vec![MsrFact::persist("SharedKdcKey", vec![b.clone(), k_bs])],
        initial_knowledge: vec![a.clone(), b.clone(), stale_ticket],
    };

    let v_a = Term::var("A");
    let v_b = Term::var("B");
    let v_kbs = Term::var("kBS");
    let v_kab = Term::var("kAB");
    let v_nb = Term::var("nb");

    let rules = vec![
        // Past honest session 1 completed: Alice ran once with Bob on kAB_old,
        // and later kAB_old was compromised by attacker (Denning-Sacco).
        MsrRule::new(
            "Session1_LeakOldKey",
            vec![MsrFact::linear(
                "OldSessionDone",
                vec![v_a.clone(), v_b.clone(), v_kab.clone()],
            )],
            vec![
                MsrFact::action("Running", vec![v_a.clone(), v_b.clone(), v_kab.clone()]),
                MsrFact::action("Compromise", vec![v_kab.clone()]),
            ],
            vec![MsrFact::out(v_kab.clone())],
        ),
        // Bob accepts any ticket {kAB, A}_{kBS} without timestamp/freshness check,
        // sends challenge {nb}_{kAB}
        MsrRule::new(
            "Bob_AcceptTicket",
            vec![
                MsrFact::linear("BobReady", vec![v_b.clone()]),
                MsrFact::persist("SharedKdcKey", vec![v_b.clone(), v_kbs.clone()]),
                MsrFact::inp(Term::senc(Term::pair(v_kab.clone(), v_a.clone()), v_kbs)),
                MsrFact::fr(v_nb.clone()),
            ],
            vec![],
            vec![
                MsrFact::linear(
                    "Bob_ChallengeSent",
                    vec![v_b.clone(), v_a.clone(), v_kab.clone(), v_nb.clone()],
                ),
                MsrFact::out(Term::senc(v_nb.clone(), v_kab.clone())),
            ],
        ),
        // Bob receives {dec(nb)}_{kAB} and commits to having an authentic session with A on kAB!
        MsrRule::new(
            "Bob_Finish",
            vec![
                MsrFact::linear(
                    "Bob_ChallengeSent",
                    vec![v_b.clone(), v_a.clone(), v_kab.clone(), v_nb.clone()],
                ),
                MsrFact::inp(Term::senc(Term::app("dec", vec![v_nb]), v_kab.clone())),
            ],
            vec![MsrFact::action("Commit", vec![v_b, v_a, v_kab])],
            vec![],
        ),
    ];

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::InjectiveAgreement {
            commit_event: "Commit".to_string(),
            running_event: "Running".to_string(),
        }],
        &MsrBudget::default(),
    );

    match verdict {
        MsrVerdict::AttackFound {
            steps,
            property_violated,
            ..
        } => {
            assert!(property_violated.contains("InjectiveAgreement"));
            assert!(
                steps.iter().any(|s| s.rule_name == "Bob_Finish"),
                "attacker must complete Bob's challenge-response using replayed stale ticket"
            );
            eprintln!(
                "[Test 3] Denning–Sacco stale-key replay caught in {} steps ({:?})",
                steps.len(),
                t0.elapsed()
            );
        }
        other => panic!("expected Denning–Sacco AttackFound on Symmetric NS, got: {other:?}"),
    }
}

// ============================================================================
// Test 4: Unauthenticated Diffie–Hellman -> AttackFound (Active MITM via DH eq!)
// ============================================================================

#[test]
fn test_04_unauthenticated_dh_catches_active_mitm() {
    let t0 = Instant::now();
    let g = Term::generator();
    let initial = MsrInitialState {
        linear_facts: vec![
            MsrFact::linear("AliceInit", vec![Term::pub_const("A")]),
            MsrFact::linear("BobInit", vec![Term::pub_const("B")]),
        ],
        persist_facts: vec![],
        initial_knowledge: vec![g.clone()],
    };

    let v_a = Term::var("a");
    let v_b = Term::var("b");
    let v_y = Term::var("Y");
    let v_x = Term::var("X");

    let rules = vec![
        MsrRule::new(
            "Alice_SendShare",
            vec![
                MsrFact::linear("AliceInit", vec![Term::pub_const("A")]),
                MsrFact::fr(v_a.clone()),
            ],
            vec![],
            vec![
                MsrFact::linear("AliceWait", vec![v_a.clone()]),
                MsrFact::out(Term::dh_exp(g.clone(), v_a.clone())),
            ],
        ),
        MsrRule::new(
            "Bob_SendShare",
            vec![
                MsrFact::linear("BobInit", vec![Term::pub_const("B")]),
                MsrFact::fr(v_b.clone()),
            ],
            vec![],
            vec![
                MsrFact::linear("BobWait", vec![v_b.clone()]),
                MsrFact::out(Term::dh_exp(g.clone(), v_b.clone())),
            ],
        ),
        MsrRule::new(
            "Alice_DeriveKey",
            vec![
                MsrFact::linear("AliceWait", vec![v_a.clone()]),
                MsrFact::inp(v_y.clone()),
            ],
            vec![MsrFact::action(
                "Secret",
                vec![Term::dh_exp(v_y, v_a)],
            )],
            vec![],
        ),
        MsrRule::new(
            "Bob_DeriveKey",
            vec![
                MsrFact::linear("BobWait", vec![v_b.clone()]),
                MsrFact::inp(v_x.clone()),
            ],
            vec![MsrFact::action(
                "Secret",
                vec![Term::dh_exp(v_x, v_b)],
            )],
            vec![],
        ),
    ];

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::Secrecy {
            label: "Secret".to_string(),
            allow_compromise_before_heal: false,
        }],
        &MsrBudget::default(),
    );

    match verdict {
        MsrVerdict::AttackFound {
            steps,
            property_violated,
            attacker_knowledge_witness,
        } => {
            assert!(property_violated.contains("Secrecy"));
            assert!(attacker_knowledge_witness.is_some());
            eprintln!(
                "[Test 4] Unauthenticated DH active MITM caught in {} steps ({:?}), witness={:?}",
                steps.len(),
                t0.elapsed(),
                attacker_knowledge_witness
            );
        }
        other => panic!("expected DH MITM AttackFound, got: {other:?}"),
    }
}

// ============================================================================
// Test 5: Authenticated DH / TLS 1.3-style Signed Ephemeral DH -> Verified (Secrecy + FS!)
// ============================================================================

#[test]
fn test_05_authenticated_dh_tls13_verified_secrecy_and_forward_secrecy() {
    let t0 = Instant::now();
    let g = Term::generator();
    let c = Term::pub_const("Client");
    let s = Term::pub_const("Server");
    let sk_s = Term::fresh("skS", 0);
    let pk_s = Term::pk(sk_s.clone());

    let initial = MsrInitialState {
        linear_facts: vec![
            MsrFact::linear("ClientInit", vec![c.clone(), s.clone()]),
            MsrFact::linear("ServerReady", vec![s.clone()]),
            MsrFact::linear("CanCompromiseLtk", vec![s.clone()]),
        ],
        persist_facts: vec![
            MsrFact::persist("ServerLtk", vec![s.clone(), sk_s.clone()]),
            MsrFact::persist("ServerPk", vec![s.clone(), pk_s.clone()]),
        ],
        initial_knowledge: vec![g.clone(), c.clone(), s.clone(), pk_s],
    };

    let v_a = Term::var("a");
    let v_b = Term::var("b");
    let v_gx = Term::var("gX");
    let v_gy = Term::var("gY");
    let v_sks = Term::var("skS");
    let v_pks = Term::var("pkS");

    let rules = vec![
        // Client sends ephemeral g^a
        MsrRule::new(
            "Client_Hello",
            vec![
                MsrFact::linear("ClientInit", vec![c.clone(), s.clone()]),
                MsrFact::fr(v_a.clone()),
            ],
            vec![],
            vec![
                MsrFact::linear("ClientWait", vec![v_a.clone()]),
                MsrFact::out(Term::dh_exp(g.clone(), v_a.clone())),
            ],
        ),
        // Server receives gX, generates ephemeral b, signs transcript <gX, g^b> under skS
        MsrRule::new(
            "Server_Hello_CertVerify",
            vec![
                MsrFact::linear("ServerReady", vec![s.clone()]),
                MsrFact::persist("ServerLtk", vec![s.clone(), v_sks.clone()]),
                MsrFact::inp(v_gx.clone()),
                MsrFact::fr(v_b.clone()),
            ],
            vec![],
            vec![MsrFact::out(Term::pair(
                Term::dh_exp(g.clone(), v_b.clone()),
                Term::sign(
                    Term::pair(v_gx, Term::dh_exp(g.clone(), v_b)),
                    v_sks.clone(),
                ),
            ))],
        ),
        // Client verifies server signature over <g^a, gY> using Server's public key, derives session key
        MsrRule::new(
            "Client_Finish",
            vec![
                MsrFact::linear("ClientWait", vec![v_a.clone()]),
                MsrFact::persist("ServerPk", vec![s.clone(), v_pks.clone()]),
                MsrFact::persist("ServerLtk", vec![s.clone(), v_sks.clone()]),
                MsrFact::inp(Term::pair(
                    v_gy.clone(),
                    Term::sign(
                        Term::pair(Term::dh_exp(g.clone(), v_a.clone()), v_gy.clone()),
                        v_sks,
                    ),
                )),
            ],
            vec![MsrFact::action(
                "Secret",
                vec![Term::kdf(vec![Term::dh_exp(v_gy, v_a)])],
            )],
            vec![MsrFact::linear("SessionComplete", vec![c, s.clone()])],
        ),
        // Post-session long-term key compromise (tests Forward Secrecy!)
        MsrRule::new(
            "Compromise_ServerLtk",
            vec![
                MsrFact::linear("SessionComplete", vec![Term::pub_const("Client"), s.clone()]),
                MsrFact::linear("CanCompromiseLtk", vec![s.clone()]),
                MsrFact::persist("ServerLtk", vec![s.clone(), Term::var("skS_leak")]),
            ],
            vec![MsrFact::action("Compromise", vec![s])],
            vec![MsrFact::out(Term::var("skS_leak"))],
        ),
    ];

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[
            TraceProperty::Secrecy {
                label: "Secret".to_string(),
                allow_compromise_before_heal: false,
            },
            TraceProperty::ForwardSecrecy {
                secret_event: "Secret".to_string(),
                compromise_event: "Compromise".to_string(),
            },
        ],
        &MsrBudget::default(),
    );

    match verdict {
        MsrVerdict::Verified {
            states_explored,
            max_depth_reached,
        } => {
            assert!(states_explored > 0);
            assert!(max_depth_reached >= 4, "must reach post-session LTK compromise depth");
            eprintln!(
                "[Test 5] TLS 1.3 Signed Ephemeral DH verified (Secrecy + Forward Secrecy, {states_explored} states) in {:?}",
                t0.elapsed()
            );
        }
        other => panic!("expected TLS 1.3 Signed Ephemeral DH to be Verified, got: {other:?}"),
    }
}

// ============================================================================
// Test 6: Signal Double Ratchet WITH DH Ratchet Healing -> Verified (PCS holds!)
// ============================================================================

#[test]
fn test_06_signal_double_ratchet_with_dh_healing_verified_pcs() {
    let t0 = Instant::now();
    let g = Term::generator();
    let rk0 = Term::fresh("rk0", 0);
    let ck0 = Term::fresh("ck0", 0);

    let initial = MsrInitialState {
        linear_facts: vec![MsrFact::linear("RatchetEpoch0", vec![rk0, ck0])],
        persist_facts: vec![],
        initial_knowledge: vec![g.clone()],
    };

    let v_rk0 = Term::var("rk0");
    let v_ck0 = Term::var("ck0");
    let v_ea = Term::var("eA");
    let v_eb = Term::var("eB");

    let rules = vec![
        // Step 1: Compromise leaks epoch-0 root key and chain key to adversary!
        MsrRule::new(
            "Compromise_State",
            vec![MsrFact::linear(
                "RatchetEpoch0",
                vec![v_rk0.clone(), v_ck0.clone()],
            )],
            vec![MsrFact::action("Compromise", vec![Term::pub_const("Alice")])],
            vec![
                MsrFact::linear("Compromised", vec![v_rk0.clone(), v_ck0.clone()]),
                MsrFact::out(Term::pair(v_rk0.clone(), v_ck0)),
            ],
        ),
        // Step 2: DH Ratchet Healing — fresh ephemeral DH exchange injects uncompromised entropy
        MsrRule::new(
            "DH_Ratchet_Heal",
            vec![
                MsrFact::linear("Compromised", vec![v_rk0.clone(), Term::var("ck_old")]),
                MsrFact::fr(v_ea.clone()),
                MsrFact::fr(v_eb.clone()),
            ],
            vec![
                MsrFact::action("Heal", vec![Term::pub_const("Alice")]),
                MsrFact::action(
                    "Secret",
                    vec![Term::kdf(vec![
                        v_rk0.clone(),
                        Term::dh_exp(Term::dh_exp(g.clone(), v_ea.clone()), v_eb.clone()),
                    ])],
                ),
            ],
            vec![
                // Both DH public ratchet keys go over the public wire
                MsrFact::out(Term::dh_exp(g.clone(), v_ea)),
                MsrFact::out(Term::dh_exp(g, v_eb)),
                MsrFact::linear("HealedEpoch1", vec![v_rk0]),
            ],
        ),
    ];

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::PostCompromiseSecurity {
            secret_event: "Secret".to_string(),
            compromise_event: "Compromise".to_string(),
            heal_event: "Heal".to_string(),
        }],
        &MsrBudget::default(),
    );

    match verdict {
        MsrVerdict::Verified {
            states_explored, ..
        } => {
            assert!(states_explored >= 2);
            eprintln!(
                "[Test 6] Signal Double Ratchet WITH DH healing verified PCS ({states_explored} states) in {:?}",
                t0.elapsed()
            );
        }
        other => panic!("expected Signal Double Ratchet WITH DH healing to satisfy PCS, got: {other:?}"),
    }
}

// ============================================================================
// Test 7: Signal Double Ratchet WITHOUT DH Ratchet Healing -> AttackFound (PCS violated!)
// ============================================================================

#[test]
fn test_07_signal_double_ratchet_without_dh_healing_violates_pcs() {
    let t0 = Instant::now();
    let rk0 = Term::fresh("rk0", 0);
    let ck0 = Term::fresh("ck0", 0);

    let initial = MsrInitialState {
        linear_facts: vec![MsrFact::linear("RatchetEpoch0", vec![rk0, ck0])],
        persist_facts: vec![],
        initial_knowledge: vec![],
    };

    let v_rk0 = Term::var("rk0");
    let v_ck0 = Term::var("ck0");

    let rules = vec![
        MsrRule::new(
            "Compromise_State",
            vec![MsrFact::linear(
                "RatchetEpoch0",
                vec![v_rk0.clone(), v_ck0.clone()],
            )],
            vec![MsrFact::action("Compromise", vec![Term::pub_const("Alice")])],
            vec![
                MsrFact::linear("Compromised", vec![v_rk0.clone(), v_ck0.clone()]),
                MsrFact::out(Term::pair(v_rk0, v_ck0.clone())),
            ],
        ),
        // Symmetric-only KDF ratchet (NO fresh DH exchange!)
        MsrRule::new(
            "Symmetric_Ratchet_NoDH",
            vec![MsrFact::linear(
                "Compromised",
                vec![Term::var("rk_old"), v_ck0.clone()],
            )],
            vec![
                MsrFact::action("Heal", vec![Term::pub_const("Alice")]),
                MsrFact::action(
                    "Secret",
                    vec![Term::kdf(vec![
                        Term::kdf(vec![v_ck0, Term::pub_const("step")]),
                        Term::pub_const("msg"),
                    ])],
                ),
            ],
            vec![],
        ),
    ];

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::PostCompromiseSecurity {
            secret_event: "Secret".to_string(),
            compromise_event: "Compromise".to_string(),
            heal_event: "Heal".to_string(),
        }],
        &MsrBudget::default(),
    );

    match verdict {
        MsrVerdict::AttackFound {
            steps,
            property_violated,
            attacker_knowledge_witness,
        } => {
            assert!(property_violated.contains("PostCompromiseSecurity"));
            assert_eq!(steps.len(), 2);
            assert!(attacker_knowledge_witness.is_some());
            eprintln!(
                "[Test 7] Signal Double Ratchet WITHOUT DH healing caught PCS violation in {:?}",
                t0.elapsed()
            );
        }
        other => panic!("expected PCS AttackFound without DH ratchet, got: {other:?}"),
    }
}

// ============================================================================
// Test 8: MLS TreeKEM Remove WITHOUT vs WITH Direct-Path Blanking
// ============================================================================

fn build_mls_treekem_model(blank_direct_path: bool) -> (MsrInitialState, Vec<MsrRule>) {
    let a = Term::pub_const("Alice");
    let b = Term::pub_const("Bob");
    let c = Term::pub_const("Charlie");
    let ep1 = Term::pub_const("epoch_1");

    let sk_a = Term::fresh("skA", 0);
    let sk_b = Term::fresh("skB", 0);
    let sk_c = Term::fresh("skC", 0);
    let node_k0 = Term::fresh("parent_node_k0", 0);
    let ep_sec0 = Term::fresh("epoch_secret_0", 0);

    // Charlie (revoked member) already holds epoch_0 secrets and his own leaf key skC,
    // plus the shared parent node key `node_k0` from epoch_0!
    let initial = MsrInitialState {
        linear_facts: vec![
            MsrFact::linear("GroupEpoch0", vec![ep_sec0.clone(), node_k0.clone()]),
            MsrFact::linear("RevokedMemberCheck", vec![c.clone(), ep1.clone()]),
        ],
        persist_facts: vec![
            MsrFact::persist("LeafPk", vec![a.clone(), Term::pk(sk_a.clone())]),
            MsrFact::persist("LeafPk", vec![b.clone(), Term::pk(sk_b.clone())]),
        ],
        initial_knowledge: vec![
            a,
            b,
            c.clone(),
            ep1.clone(),
            Term::pk(sk_a),
            Term::pk(sk_b),
            Term::pk(sk_c.clone()),
            sk_c,
            ep_sec0,
            node_k0,
        ],
    };

    let v_ep0 = Term::var("ep0");
    let v_nk0 = Term::var("nk0");
    let v_ep1_sec = Term::var("ep1_sec");
    let v_msg1 = Term::var("msg1");
    let v_seed = Term::var("fresh_leaf_seed");
    let v_pka = Term::var("pkA");
    let v_pkb = Term::var("pkB");

    let remove_rule = if blank_direct_path {
        // RFC 9420 compliant: blank Charlie's direct path and encrypt fresh path secret
        // ONLY to remaining members Alice and Bob's leaf public keys!
        let fresh_nk1 = Term::hash(v_seed.clone());
        let ep1_secret = Term::kdf(vec![v_ep0, fresh_nk1.clone()]);
        MsrRule::new(
            "MLS_Remove_WithBlanking",
            vec![
                MsrFact::linear("GroupEpoch0", vec![Term::var("ep0"), v_nk0]),
                MsrFact::persist("LeafPk", vec![Term::pub_const("Alice"), v_pka.clone()]),
                MsrFact::persist("LeafPk", vec![Term::pub_const("Bob"), v_pkb.clone()]),
                MsrFact::fr(v_seed),
                MsrFact::fr(v_msg1.clone()),
            ],
            vec![
                MsrFact::action("Revoke", vec![c.clone(), ep1.clone()]),
                MsrFact::action("Secret", vec![v_msg1.clone()]),
            ],
            vec![
                MsrFact::out(Term::aenc(fresh_nk1.clone(), v_pka)),
                MsrFact::out(Term::aenc(fresh_nk1, v_pkb)),
                MsrFact::out(Term::senc(v_msg1.clone(), ep1_secret)),
                MsrFact::persist("Epoch1Plaintext", vec![ep1.clone(), v_msg1]),
            ],
        )
    } else {
        // BUG: Remove Charlie WITHOUT blanking his direct-path parent node `nk0`!
        // Commit encrypts new epoch_secret_1 under stale `nk0` still known to Charlie!
        MsrRule::new(
            "MLS_Remove_NoBlanking",
            vec![
                MsrFact::linear("GroupEpoch0", vec![v_ep0, v_nk0.clone()]),
                MsrFact::fr(v_ep1_sec.clone()),
                MsrFact::fr(v_msg1.clone()),
            ],
            vec![
                MsrFact::action("Revoke", vec![c.clone(), ep1.clone()]),
                MsrFact::action("Secret", vec![v_msg1.clone()]),
            ],
            vec![
                MsrFact::out(Term::senc(v_ep1_sec.clone(), v_nk0)),
                MsrFact::out(Term::senc(v_msg1.clone(), v_ep1_sec)),
                MsrFact::persist("Epoch1Plaintext", vec![ep1.clone(), v_msg1]),
            ],
        )
    };

    // Revoked member Charlie attempts to decrypt epoch_1 plaintext from network knowledge
    let revoked_decrypt_rule = MsrRule::new(
        "RevokedMember_DecryptEpoch1",
        vec![
            MsrFact::linear("RevokedMemberCheck", vec![c.clone(), ep1.clone()]),
            MsrFact::persist("Epoch1Plaintext", vec![ep1.clone(), Term::var("m")]),
            MsrFact::k(Term::var("m")),
        ],
        vec![MsrFact::action("Decrypt", vec![c, ep1])],
        vec![],
    );

    (initial, vec![remove_rule, revoked_decrypt_rule])
}

#[test]
fn test_08_mls_treekem_remove_without_vs_with_direct_path_blanking() {
    let t0 = Instant::now();
    let props = vec![
        TraceProperty::RevocationEnforced {
            revoke_event: "Revoke".to_string(),
            decrypt_event: "Decrypt".to_string(),
        },
        TraceProperty::Secrecy {
            label: "Secret".to_string(),
            allow_compromise_before_heal: false,
        },
    ];

    // 1. WITHOUT blanking -> AttackFound (revoked Charlie decrypts epoch_1!)
    let (init_bug, rules_bug) = build_mls_treekem_model(false);
    let buggy_verdict = verify_msr_protocol(&init_bug, &rules_bug, &props, &MsrBudget::default());
    assert!(
        matches!(buggy_verdict, MsrVerdict::AttackFound { .. }),
        "MLS TreeKEM without direct-path blanking must be AttackFound: {buggy_verdict:?}"
    );

    // 2. WITH blanking -> Verified (Charlie cannot derive epoch_1 secret or decrypt!)
    let (init_fix, rules_fix) = build_mls_treekem_model(true);
    let fixed_verdict = verify_msr_protocol(&init_fix, &rules_fix, &props, &MsrBudget::default());
    assert!(
        matches!(fixed_verdict, MsrVerdict::Verified { .. }),
        "MLS TreeKEM with direct-path blanking must be Verified: {fixed_verdict:?}"
    );
    eprintln!(
        "[Test 8] MLS TreeKEM (buggy=AttackFound, blanked=Verified) checked in {:?}",
        t0.elapsed()
    );
}

// ============================================================================
// Test 9: Horn-Clause Unbounded Secrecy + XOR/DH/Decryption/Pairing Equational Theory
// ============================================================================

#[test]
fn test_09_horn_unbounded_secrecy_and_equational_unification() {
    let t0 = Instant::now();

    // --- 9a. Equational Normalization Tests ---
    let g = Term::generator();
    let g1 = Term::pub_const("g1");
    let g2 = Term::pub_const("g2");
    let a = Term::fresh("a", 0);
    let b = Term::fresh("b", 0);
    let m = Term::fresh("m", 0);
    let k = Term::fresh("k", 0);
    let sk = Term::fresh("sk", 0);

    // DH commutativity: exp(exp(g, a), b) == exp(exp(g, b), a)
    let dh_ab = Term::dh_exp(Term::dh_exp(g.clone(), a.clone()), b.clone());
    let dh_ba = Term::dh_exp(Term::dh_exp(g.clone(), b.clone()), a.clone());
    assert!(dh_ab.eq_modulo(&dh_ba));

    // Symmetric & asymmetric decryption cancellation
    assert_eq!(Term::sdec(Term::senc(m.clone(), k.clone()), k.clone()).normalize(), m);
    assert_eq!(
        Term::adec(Term::aenc(m.clone(), Term::pk(sk.clone())), sk.clone()).normalize(),
        m
    );
    assert_ne!(
        Term::sdec(Term::senc(m.clone(), k.clone()), Term::fresh("k2", 0)).normalize(),
        m
    );

    // XOR cancellation & AC canonicalization
    assert_eq!(Term::xor(a.clone(), a.clone()).normalize(), Term::zero());
    assert_eq!(Term::xor(a.clone(), Term::zero()).normalize(), a);
    assert_eq!(
        Term::xor(Term::xor(a.clone(), b.clone()), a.clone()).normalize(),
        b
    );
    assert!(Term::xor(a.clone(), b.clone()).eq_modulo(&Term::xor(b.clone(), a.clone())));

    // Bilinear pairing: pair_e(exp(g1, a), exp(g2, b)) == pair_e(exp(g1, b), exp(g2, a))
    let p_ab = Term::pair_e(Term::dh_exp(g1.clone(), a.clone()), Term::dh_exp(g2.clone(), b.clone()));
    let p_ba = Term::pair_e(Term::dh_exp(g1.clone(), b.clone()), Term::dh_exp(g2.clone(), a.clone()));
    assert!(p_ab.eq_modulo(&p_ba));

    // --- 9b. Unification & Occurs-Check Tests ---
    // Occurs-check must reject infinite term X = <X, a>
    assert!(unify(&Term::var("X"), &Term::pair(Term::var("X"), a.clone())).is_none());

    // DH exponent unification with variable in arbitrary sort order
    let dh_pat = Term::dh_exp(Term::dh_exp(g.clone(), Term::var("X")), Term::pub_const("z"));
    let dh_tgt = Term::dh_exp(Term::dh_exp(g.clone(), Term::pub_const("a")), Term::pub_const("z"));
    let u_dh = unify(&dh_pat, &dh_tgt).expect("DH equational unification must succeed");
    assert_eq!(u_dh.get("X"), Some(&Term::pub_const("a")));

    // XOR finite-variant unification: xor(X, a) = b  ==>  X = xor(a, b)
    let xor_unifiers = unify_equational(&Term::xor(Term::var("X"), a.clone()), &b);
    assert!(
        xor_unifiers
            .iter()
            .any(|s| apply_subst(&Term::xor(Term::var("X"), a.clone()), s) == b),
        "XOR equational unification must solve xor(X, a) = b: {xor_unifiers:?}"
    );

    // Bilinear pairing unification
    let p_pat = Term::pair_e(
        Term::dh_exp(g1.clone(), Term::var("X")),
        Term::dh_exp(g2.clone(), b.clone()),
    );
    let u_pair = unify(&p_pat, &p_ba).expect("bilinear pairing unification must succeed");
    assert_eq!(u_pair.get("X"), Some(&a));

    // --- 9c. Engine A: Horn-Clause Unbounded Secrecy (Verified) ---
    let secret = Term::fresh("top_secret", 0);
    let sess_k = Term::fresh("sess_k", 0);
    let secure_clauses = vec![
        // Protocol outputs senc(secret, sess_k) and an encryption oracle under an unrelated key
        HornClause::fact(
            "emit_ct",
            HornFact::Attacker(Term::senc(secret.clone(), sess_k.clone())),
        ),
        HornClause::new(
            "hash_oracle",
            vec![HornFact::Attacker(Term::var("x"))],
            HornFact::Attacker(Term::hash(Term::pair(Term::var("x"), sess_k.clone()))),
        ),
    ];
    let verdict_safe = verify_horn_secrecy(
        &secure_clauses,
        &HornFact::Attacker(secret.clone()),
        &HornBudget::default(),
    );
    assert!(
        matches!(verdict_safe, SymbolicVerdict::SecrecyVerified { .. }),
        "unbounded Horn secrecy must verify encrypted secret: {verdict_safe:?}"
    );

    // --- 9d. Engine A: Horn-Clause Attack Derivation with XOR + DH Normalization ---
    let dh_secret = Term::dh_exp(Term::dh_exp(g.clone(), a.clone()), b.clone());
    let masked = Term::xor(secret.clone(), dh_secret.clone());
    let leaky_clauses = vec![
        HornClause::fact("pub_g_a", HornFact::Attacker(Term::dh_exp(g, a))),
        HornClause::fact("leak_b", HornFact::Attacker(b)),
        HornClause::fact("emit_masked", HornFact::Attacker(masked)),
    ];
    let verdict_attack = verify_horn_secrecy(
        &leaky_clauses,
        &HornFact::Attacker(secret.clone()),
        &HornBudget::default(),
    );
    match verdict_attack {
        SymbolicVerdict::AttackFound {
            trace,
            derived_fact,
        } => {
            assert_eq!(derived_fact, HornFact::Attacker(secret));
            assert!(!trace.is_empty(), "attack trace must contain derivation steps");
        }
        other => panic!("expected Horn AttackFound via DH+XOR derivation, got: {other:?}"),
    }

    // Also sanity-check intruder closure directly on XOR cancellation
    let mut kn = BTreeSet::new();
    kn.insert(Term::xor(m.clone(), k.clone()));
    kn.insert(k);
    close_intruder_knowledge(&mut kn);
    assert!(attacker_can_derive(&kn, &m));

    eprintln!("[Test 9] Horn unbounded secrecy + equational unification passed in {:?}", t0.elapsed());
}

// ============================================================================
// Test 10: End-to-End `.oven` Lowering (`analyze_ir_symbolic`) + Sub-50ms Speed Check
// ============================================================================

#[test]
fn test_10_end_to_end_oven_ir_lowering_and_sub_50ms_speed() {
    let t0 = Instant::now();

    // 1. Real `.oven` protocol with `on_heal` that refreshes entropy (PCS + Secrecy Verified)
    let secure_oven = r#"
level L1

protocol SecureKemRatchet(delta: Nat)
  requires delta >= 1
  threat Mobile(threshold: 1)
:
  round 0:
    Server:
      (pk_kem, sk_kem) = MLKEM.keygen(768)
    Server -> Client: pk_kem

  round 1:
    Client:
      (ct_kem, ss_c) = MLKEM.encaps(pk_kem)
      k_sess = SHA256(ss_c || Client || Server)
    Client -> Server: ct_kem

  on_heal(member):
    delta_share <-$ Z_q
    epoch_key = SHA256(delta_share || member)
"#;

    let broken_oven = r#"
level L1

protocol BrokenNoFreshHeal(delta: Nat)
  threat Mobile(threshold: 1)
:
  round 0:
    Alice:
      r_a <-$ Z_q
      pub_a = r_a * G
    Alice -> Bob: pub_a

  round 1:
    Bob:
      r_b <-$ Z_q
      k_sess = SHA256(r_b * pub_a)
    Bob -> Alice: r_b

  on_heal(member):
    epoch_key = SHA256(member)
"#;

    let ast_secure = parse(secure_oven).expect("secure .oven protocol must parse");
    let compiled_secure = lower_and_check(ast_secure);
    let ast_broken = parse(broken_oven).expect("broken .oven protocol must parse");
    let compiled_broken = lower_and_check(ast_broken);

    let t_sym = Instant::now();
    let models_secure = lower_ir_to_msr_models(&compiled_secure.ir);
    assert_eq!(models_secure.len(), 1);
    assert_eq!(models_secure[0].protocol_name, "SecureKemRatchet");
    assert!(models_secure[0].has_on_heal);
    assert!(!models_secure[0].rules.is_empty());

    let reports_secure = analyze_ir_symbolic(&compiled_secure.ir, &MsrBudget::default());
    assert_eq!(reports_secure.len(), 1);
    assert!(
        matches!(reports_secure[0].overall_verdict, MsrVerdict::Verified { .. }),
        "SecureKemRatchet with fresh on_heal must verify: {:?}",
        reports_secure[0]
    );

    let reports_broken = analyze_ir_symbolic(&compiled_broken.ir, &MsrBudget::default());
    assert_eq!(reports_broken.len(), 1);
    assert!(
        matches!(reports_broken[0].overall_verdict, MsrVerdict::AttackFound { .. }),
        "BrokenNoFreshHeal must be caught as AttackFound: {:?}",
        reports_broken[0]
    );

    let sym_elapsed = t_sym.elapsed();
    let total_elapsed = t0.elapsed();
    eprintln!(
        "[Test 10] End-to-end .oven symbolic lowering+verification: {:?} (total incl. parse+IR: {:?})",
        sym_elapsed, total_elapsed
    );
    assert!(
        sym_elapsed.as_millis() < 50,
        "symbolic lowering + verification of both .oven protocols must complete in <50ms, took {:?}",
        sym_elapsed
    );
}

// ============================================================================
// Test 11: Denning–Sacco (1981) Timestamp-Fixed Symmetric NS -> Verified!
// ============================================================================

#[test]
fn test_11_denning_sacco_1981_timestamp_fix_blocks_stale_replay() {
    let t0 = Instant::now();
    let a = Term::pub_const("A");
    let b = Term::pub_const("B");
    let ts_old = Term::pub_const("ts_1000");
    let ts_now = Term::pub_const("ts_5000");
    let k_bs = Term::fresh("kBS", 0);
    let k_ab_old = Term::fresh("kAB_old", 0);
    let k_ab_fresh = Term::fresh("kAB_fresh", 0);

    // Stale ticket carries old timestamp `ts_1000`, fresh ticket carries `ts_5000`
    let stale_ticket = Term::senc(
        Term::pair(k_ab_old.clone(), Term::pair(a.clone(), ts_old)),
        k_bs.clone(),
    );
    let fresh_ticket = Term::senc(
        Term::pair(k_ab_fresh.clone(), Term::pair(a.clone(), ts_now.clone())),
        k_bs.clone(),
    );

    let initial = MsrInitialState {
        linear_facts: vec![
            MsrFact::linear("AliceFreshRun", vec![a.clone(), b.clone(), k_ab_fresh]),
            MsrFact::linear("BobEpochNow", vec![b.clone(), ts_now]),
        ],
        persist_facts: vec![MsrFact::persist("SharedKdcKey", vec![b.clone(), k_bs])],
        // Even with compromised `k_ab_old` AND stale ticket on wire, Bob rejects `ts_1000`!
        initial_knowledge: vec![a, b, stale_ticket, k_ab_old, fresh_ticket],
    };

    let v_a = Term::var("A");
    let v_b = Term::var("B");
    let v_kbs = Term::var("kBS");
    let v_kab = Term::var("kAB");
    let v_ts = Term::var("ts");
    let v_nb = Term::var("nb");

    let rules = vec![
        MsrRule::new(
            "Alice_StartFresh",
            vec![MsrFact::linear(
                "AliceFreshRun",
                vec![v_a.clone(), v_b.clone(), v_kab.clone()],
            )],
            vec![MsrFact::action("Running", vec![v_a.clone(), v_b.clone(), v_kab.clone()])],
            vec![MsrFact::linear(
                "Alice_Respond",
                vec![v_a.clone(), v_b.clone(), v_kab.clone()],
            )],
        ),
        // Bob strictly requires the ticket's encrypted timestamp to match `ts_now`!
        MsrRule::new(
            "Bob_AcceptTimestampedTicket",
            vec![
                MsrFact::linear("BobEpochNow", vec![v_b.clone(), v_ts.clone()]),
                MsrFact::persist("SharedKdcKey", vec![v_b.clone(), v_kbs.clone()]),
                MsrFact::inp(Term::senc(
                    Term::pair(v_kab.clone(), Term::pair(v_a.clone(), v_ts)),
                    v_kbs,
                )),
                MsrFact::fr(v_nb.clone()),
            ],
            vec![],
            vec![
                MsrFact::linear(
                    "Bob_WaitResp",
                    vec![v_b.clone(), v_a.clone(), v_kab.clone(), v_nb.clone()],
                ),
                MsrFact::out(Term::senc(v_nb.clone(), v_kab.clone())),
            ],
        ),
        MsrRule::new(
            "Alice_AnswerChallenge",
            vec![
                MsrFact::linear("Alice_Respond", vec![v_a.clone(), v_b.clone(), v_kab.clone()]),
                MsrFact::inp(Term::senc(v_nb.clone(), v_kab.clone())),
            ],
            vec![],
            vec![MsrFact::out(Term::senc(
                Term::app("dec", vec![v_nb.clone()]),
                v_kab.clone(),
            ))],
        ),
        MsrRule::new(
            "Bob_Finish",
            vec![
                MsrFact::linear(
                    "Bob_WaitResp",
                    vec![v_b.clone(), v_a.clone(), v_kab.clone(), v_nb.clone()],
                ),
                MsrFact::inp(Term::senc(Term::app("dec", vec![v_nb]), v_kab.clone())),
            ],
            vec![MsrFact::action("Commit", vec![v_b, v_a, v_kab])],
            vec![],
        ),
    ];

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::InjectiveAgreement {
            commit_event: "Commit".to_string(),
            running_event: "Running".to_string(),
        }],
        &MsrBudget::default(),
    );
    assert!(
        matches!(verdict, MsrVerdict::Verified { .. }),
        "Denning–Sacco timestamped ticket must block stale replay: {verdict:?}"
    );
    eprintln!("[Test 11] Denning–Sacco 1981 timestamp fix verified in {:?}", t0.elapsed());
}

// ============================================================================
// Test 12: Static RSA Key Transport Violates Forward Secrecy -> AttackFound!
// ============================================================================

#[test]
fn test_12_static_rsa_key_transport_violates_forward_secrecy() {
    let t0 = Instant::now();
    let s = Term::pub_const("Server");
    let sk_s = Term::fresh("skS_rsa", 0);
    let pk_s = Term::pk(sk_s.clone());

    let initial = MsrInitialState {
        linear_facts: vec![
            MsrFact::linear("ClientReady", vec![s.clone()]),
            MsrFact::linear("CanCompromiseLtk", vec![s.clone()]),
        ],
        persist_facts: vec![
            MsrFact::persist("ServerLtk", vec![s.clone(), sk_s]),
            MsrFact::persist("ServerPk", vec![s.clone(), pk_s.clone()]),
        ],
        initial_knowledge: vec![s.clone(), pk_s],
    };

    let v_pms = Term::var("pms");
    let v_pks = Term::var("pkS");
    let v_sks = Term::var("skS");

    let rules = vec![
        // Client encrypts fresh pre-master secret under Server's static RSA public key
        MsrRule::new(
            "Client_RsaKeyExchange",
            vec![
                MsrFact::linear("ClientReady", vec![s.clone()]),
                MsrFact::persist("ServerPk", vec![s.clone(), v_pks.clone()]),
                MsrFact::fr(v_pms.clone()),
            ],
            vec![MsrFact::action("Secret", vec![v_pms.clone()])],
            vec![
                MsrFact::out(Term::aenc(v_pms, v_pks)),
                MsrFact::linear("SessionDone", vec![s.clone()]),
            ],
        ),
        // Later, Server's static RSA private key is compromised!
        MsrRule::new(
            "Compromise_ServerRsaKey",
            vec![
                MsrFact::linear("SessionDone", vec![s.clone()]),
                MsrFact::linear("CanCompromiseLtk", vec![s.clone()]),
                MsrFact::persist("ServerLtk", vec![s.clone(), v_sks.clone()]),
            ],
            vec![MsrFact::action("Compromise", vec![s])],
            vec![MsrFact::out(v_sks)],
        ),
    ];

    let verdict = verify_msr_protocol(
        &initial,
        &rules,
        &[TraceProperty::ForwardSecrecy {
            secret_event: "Secret".to_string(),
            compromise_event: "Compromise".to_string(),
        }],
        &MsrBudget::default(),
    );
    assert!(
        matches!(verdict, MsrVerdict::AttackFound { .. }),
        "static RSA key transport must violate ForwardSecrecy upon post-session LTK compromise: {verdict:?}"
    );
    eprintln!(
        "[Test 12] Static RSA key transport ForwardSecrecy violation caught in {:?}",
        t0.elapsed()
    );
}

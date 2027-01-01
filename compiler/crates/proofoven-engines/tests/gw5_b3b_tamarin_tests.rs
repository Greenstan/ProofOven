//! Batch 3 (B3-B) regression tests for `proofoven-engines::tamarin`.
//!
//! Covers:
//! 1. `AssertEq` soundness (both operand orders + `In(aenc(...))` emit `Eq(...)`
//!    and canonical `restriction Equality:`, accepted by `validate_tamarin_model`,
//!    while unauthorized restrictions and axioms are rejected).
//! 2. `RoleStep::Output` emits `RoleOutput(...)` action fact without leaking via `Out(...)`.
//! 3. Duplicate sanitized lemma identifier guard fails closed.
//! 4. Additive `translate_to_tamarin_with_mode` (`diff_mode = false` vs `true`).
//! 5. Strict version guard on `binary_override` fails closed on unparseable,
//!    missing, old, or timed-out banners.
//! 6. `analyzed:` path binding fails closed to `UnknownInconclusive` on mismatch,
//!    suffix spoof, missing line, or duplicate lines.
//! 7. Non-blocking timeout + child-subtree cleanup returns in `< 5s` even when a
//!    grandchild process keeps stdout/stderr open.

use proofoven_engines::tamarin::translate_to_tamarin_with_mode;
use proofoven_engines::{
    run_tamarin, translate_to_tamarin, validate_tamarin_model, ModelError, ObligationKind,
    OverallEngineStatus, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SecurityObligation,
    SymTerm, SymbolicFragment, SymbolicProtocolModel, TamarinExecError, TamarinRunOptions,
    ThreatModel,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn base_two_party_model(name: &str, alice_steps: Vec<RoleStep>, bob_steps: Vec<RoleStep>) -> SymbolicProtocolModel {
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
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: alice_steps,
            },
            ProtocolRole {
                name: "Bob".to_string(),
                safe_name: "Bob".to_string(),
                index: 1,
                peer_role: Some("Alice".to_string()),
                uses_own_sk: true,
                uses_peer_pk: true,
                knows_peer_initially: true,
                steps: bob_steps,
            },
        ],
        shared_keys: Vec::new(),
        session_keys: Vec::new(),
        public_msgs: Vec::new(),
        obligations: Vec::new(),
        fragment: SymbolicFragment::SharedSubterm,
        has_pke: true,
        has_senc: false,
        has_hash: true,
        has_hmac: false,
        has_sign: false,
        has_dh: false,
        has_xor: false,
        has_diff: false,
        has_pairing: true,
        has_unframed_concat: false,
        extra_functions: Vec::new(),
    }
}

#[cfg(unix)]
fn write_mock_script(prefix: &str, body: &str) -> (PathBuf, PathBuf) {
    use std::os::unix::fs::PermissionsExt;
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_gw5_b3b_{prefix}_{}_{seq}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create mock dir");
    let script = dir.join("mock_tamarin.sh");
    std::fs::write(&script, body).expect("write mock script");
    let mut perms = std::fs::metadata(&script).expect("stat script").permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&script, perms).expect("chmod script");
    (dir, script)
}

#[test]
fn assert_eq_both_operand_orders_emit_eq_and_canonical_restriction() {
    let make_model = |name: &str, lhs: SymTerm, rhs: SymTerm| {
        let mut m = base_two_party_model(
            name,
            vec![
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
            vec![
                RoleStep::Recv {
                    from_role: "Alice".to_string(),
                    msg_var: "m1".to_string(),
                    expect: RecvExpect::AencTuple {
                        items: vec![
                            RecvPatternItem::BindVar("x".to_string()),
                            RecvPatternItem::CheckPeer,
                        ],
                    },
                },
                RoleStep::FreshNonce {
                    var: "y".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::AssertEq { lhs, rhs },
            ],
        );
        m.obligations = vec![SecurityObligation::Secrecy {
            id: "sec_alice_na".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "na".to_string(),
            is_session_key: false,
        }];
        m
    };

    let var_x = SymTerm::Var("x".to_string());
    let hash_y = SymTerm::Hash(Box::new(SymTerm::Var("y".to_string())));

    // Order 1: x == h(y) under In(aenc(...))
    let m_fwd = make_model("EqFwd", var_x.clone(), hash_y.clone());
    let tr_fwd = translate_to_tamarin(&m_fwd).expect("translate forward AssertEq");
    assert!(
        tr_fwd.source.contains("Eq(x, h(~y))"),
        "expected Eq(x, h(~y)) in:\n{}",
        tr_fwd.source
    );
    assert!(
        tr_fwd
            .source
            .contains("restriction Equality:\n  \"All x y #i. Eq(x, y) @ i ==> x = y\""),
        "expected canonical Equality restriction in:\n{}",
        tr_fwd.source
    );
    assert!(
        validate_tamarin_model(&tr_fwd.source).is_ok(),
        "canonical Equality restriction must pass validator: {}",
        tr_fwd.source
    );

    // Order 2: h(y) == x under In(aenc(...))
    let m_rev = make_model("EqRev", hash_y, var_x);
    let tr_rev = translate_to_tamarin(&m_rev).expect("translate reversed AssertEq");
    assert!(
        tr_rev.source.contains("Eq(h(~y), x)"),
        "expected Eq(h(~y), x) in:\n{}",
        tr_rev.source
    );
    assert!(
        tr_rev
            .source
            .contains("restriction Equality:\n  \"All x y #i. Eq(x, y) @ i ==> x = y\""),
        "expected canonical Equality restriction in:\n{}",
        tr_rev.source
    );
    assert!(validate_tamarin_model(&tr_rev.source).is_ok());

    // Without AssertEq, canonical Equality restriction is omitted.
    let m_no_eq = base_two_party_model(
        "NoEq",
        vec![RoleStep::FreshNonce {
            var: "na".to_string(),
            is_dh_exp: false,
        }],
        Vec::new(),
    );
    let tr_no_eq = translate_to_tamarin(&m_no_eq).expect("translate without AssertEq");
    assert!(!tr_no_eq.source.contains("restriction Equality:"));
    assert!(validate_tamarin_model(&tr_no_eq.source).is_ok());

    // Unauthorized restrictions and tampered canonical restrictions MUST be rejected.
    let evil = r#"
theory Evil
begin
restriction Evil:
  "All x #i. Foo(x)@i ==> F"
end
"#;
    assert!(validate_tamarin_model(evil).is_err());

    let tampered_eq = r#"
theory TamperedEq
begin
restriction Equality:
  "All x y #i. Eq(x, y) @ i ==> F"
end
"#;
    assert!(validate_tamarin_model(tampered_eq).is_err());

    let diff_attr_eq = r#"
theory AttrEq
begin
restriction Equality [left]:
  "All x y #i. Eq(x, y) @ i ==> x = y"
end
"#;
    assert!(validate_tamarin_model(diff_attr_eq).is_err());

    let kill_all = r#"
theory KillAll
begin
restriction KillAll:
  "All x #i. Impossible(x)@i ==> F"
end
"#;
    assert!(validate_tamarin_model(kill_all).is_err());

    let raw_axiom = r#"
theory Ax
begin
axiom Bad: "All #i. Foo()@i"
end
"#;
    assert!(validate_tamarin_model(raw_axiom).is_err());
}

#[test]
fn role_step_output_emits_role_output_action_fact_without_out() {
    let mut model = base_two_party_model(
        "RoleOutputTest",
        vec![
            RoleStep::FreshNonce {
                var: "na".to_string(),
                is_dh_exp: false,
            },
            RoleStep::FreshNonce {
                var: "nb".to_string(),
                is_dh_exp: false,
            },
            RoleStep::Output {
                term: SymTerm::Hash(Box::new(SymTerm::Tuple(vec![
                    SymTerm::Var("na".to_string()),
                    SymTerm::Var("nb".to_string()),
                ]))),
            },
        ],
        Vec::new(),
    );
    model.has_pke = false;
    model.obligations = vec![SecurityObligation::Secrecy {
        id: "sec_alice_na".to_string(),
        role: "Alice".to_string(),
        peer: "Bob".to_string(),
        var: "na".to_string(),
        is_session_key: false,
    }];
    let tr = translate_to_tamarin(&model).expect("translate RoleOutput");
    assert!(
        tr.source
            .contains("RoleOutput($agent_alice, h(<~na, ~nb>))"),
        "expected RoleOutput action fact in:\n{}",
        tr.source
    );
    assert!(
        !tr.source.contains("Out(h(<~na, ~nb>))"),
        "local RoleStep::Output must remain private (not Out):\n{}",
        tr.source
    );
    assert!(validate_tamarin_model(&tr.source).is_ok());
}

#[test]
fn duplicate_lemma_ids_return_err() {
    let make_nonce_model = |obs: Vec<SecurityObligation>| {
        let mut m = base_two_party_model(
            "DupLemma",
            vec![
                RoleStep::FreshNonce {
                    var: "na".to_string(),
                    is_dh_exp: false,
                },
                RoleStep::FreshNonce {
                    var: "nb".to_string(),
                    is_dh_exp: false,
                },
            ],
            Vec::new(),
        );
        m.has_pke = false;
        m.obligations = obs;
        m
    };

    // Exact duplicate ID
    let dup_exact = make_nonce_model(vec![
        SecurityObligation::Secrecy {
            id: "sec_same".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "na".to_string(),
            is_session_key: false,
        },
        SecurityObligation::Secrecy {
            id: "sec_same".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "nb".to_string(),
            is_session_key: false,
        },
    ]);
    assert!(
        matches!(
            translate_to_tamarin_with_mode(&dup_exact, false),
            Err(ModelError::UnsupportedConstruct(_))
        ),
        "exact duplicate lemma ID must fail closed"
    );

    // Lowercase collision in generated `sanity_ant_*` lemma name
    let dup_case = make_nonce_model(vec![
        SecurityObligation::Secrecy {
            id: "sec_A".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "na".to_string(),
            is_session_key: false,
        },
        SecurityObligation::Secrecy {
            id: "sec_a".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "nb".to_string(),
            is_session_key: false,
        },
    ]);
    assert!(
        matches!(
            translate_to_tamarin_with_mode(&dup_case, false),
            Err(ModelError::UnsupportedConstruct(_))
        ),
        "case-colliding sanity_ant_* lemma ID must fail closed"
    );

    // Collision with auto-emitted `sanity_exec_alice`
    let dup_exec = make_nonce_model(vec![SecurityObligation::Secrecy {
        id: "sanity_exec_alice".to_string(),
        role: "Alice".to_string(),
        peer: "Bob".to_string(),
        var: "na".to_string(),
        is_session_key: false,
    }]);
    assert!(
        matches!(
            translate_to_tamarin_with_mode(&dup_exec, false),
            Err(ModelError::UnsupportedConstruct(_))
        ),
        "collision with sanity_exec_alice must fail closed"
    );
}

#[test]
fn diff_mode_false_renders_left_and_omits_diff_equiv_while_true_renders_diff() {
    let mut model = base_two_party_model(
        "DiffModeTest",
        vec![
            RoleStep::FreshNonce {
                var: "na".to_string(),
                is_dh_exp: false,
            },
            RoleStep::FreshNonce {
                var: "nb".to_string(),
                is_dh_exp: false,
            },
            RoleStep::Send {
                to_role: "Bob".to_string(),
                msg_var: "m1".to_string(),
                msg: SymTerm::Diff {
                    left: Box::new(SymTerm::Var("na".to_string())),
                    right: Box::new(SymTerm::Var("nb".to_string())),
                },
            },
        ],
        Vec::new(),
    );
    model.has_pke = false;
    model.has_diff = true;
    model.obligations = vec![
        SecurityObligation::Secrecy {
            id: "sec_alice_na".to_string(),
            role: "Alice".to_string(),
            peer: "Bob".to_string(),
            var: "na".to_string(),
            is_session_key: false,
        },
        SecurityObligation::DiffEquiv {
            id: "diff_equiv".to_string(),
        },
    ];

    let trace = translate_to_tamarin_with_mode(&model, false).expect("translate trace mode");
    assert!(!trace.is_diff);
    assert!(
        trace.source.contains("Out(~na)"),
        "trace mode must render left side of diff:\n{}",
        trace.source
    );
    assert!(
        !trace.source.contains("diff("),
        "trace mode must not emit diff(...):\n{}",
        trace.source
    );
    assert!(
        trace
            .expected_obligations
            .iter()
            .any(|(id, kind)| id == "sec_alice_na" && *kind == ObligationKind::SecurityAllTraces),
        "trace mode must keep trace secrecy obligation: {:?}",
        trace.expected_obligations
    );
    assert!(
        trace
            .expected_obligations
            .iter()
            .all(|(id, kind)| id != "Observational_equivalence" && *kind != ObligationKind::Equivalence),
        "trace mode must omit DiffEquiv obligation: {:?}",
        trace.expected_obligations
    );
    assert!(validate_tamarin_model(&trace.source).is_ok());

    let diff = translate_to_tamarin_with_mode(&model, true).expect("translate diff mode");
    assert!(diff.is_diff);
    assert!(
        diff.source.contains("Out(diff(~na, ~nb))"),
        "diff mode must emit diff(left, right):\n{}",
        diff.source
    );
    assert!(
        diff.expected_obligations
            .iter()
            .any(|(id, kind)| id == "Observational_equivalence" && *kind == ObligationKind::Equivalence),
        "diff mode must include Observational_equivalence: {:?}",
        diff.expected_obligations
    );
    assert!(
        diff.expected_obligations
            .iter()
            .any(|(_, kind)| *kind == ObligationKind::SanityExistsTrace),
        "diff mode must retain sanity lemmas: {:?}",
        diff.expected_obligations
    );
    assert!(validate_tamarin_model(&diff.source).is_ok());

    // Backwards-compatible wrapper defaults to `model.has_diff` (`true`).
    let default_tr = translate_to_tamarin(&model).expect("translate default");
    assert_eq!(default_tr, diff);
}

#[cfg(unix)]
#[test]
fn binary_override_fails_closed_on_unparseable_missing_old_and_timeout_version() {
    let spthy = "theory Empty\nbegin\nend\n";
    let cases = [
        ("unparseable", "#!/bin/sh\necho 'tamarin-prover dev-snapshot'\n"),
        ("missing_banner", "#!/bin/sh\necho 'hello world'\n"),
        ("old_version", "#!/bin/sh\necho 'tamarin-prover 1.11.9, (C) test'\n"),
        ("timeout_banner", "#!/bin/sh\nsleep 8\necho 'tamarin-prover 1.12.0'\n"),
    ];

    for (label, body) in cases {
        let (dir, script) = write_mock_script(label, body);
        let opts = TamarinRunOptions {
            binary_override: Some(script),
            timeout: Duration::from_secs(5),
            ..Default::default()
        };
        let res = run_tamarin(spthy, &[], &opts);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(
            matches!(res, Err(TamarinExecError::Unavailable { .. })),
            "case `{label}` must fail closed as Unavailable, got {res:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn analyzed_path_binding_fails_closed_on_mismatch_missing_and_duplicate() {
    let spthy = "theory T\nbegin\nlemma ok: \"true\"\nend\n";
    let expected = vec![("ok".to_string(), ObligationKind::SecurityAllTraces)];

    let mk_mock = |label: &str, analyzed_lines: &str| {
        let body = format!(
            "#!/bin/sh\n\
if [ \"$1\" = \"--version\" ]; then\n\
  echo 'tamarin-prover 1.12.0, (C) test'\n\
  exit 0\n\
fi\n\
cat <<'EOF'\n\
/* All wellformedness checks were successful. */\n\
summary of summaries:\n\
\n\
{analyzed_lines}\n\
\n\
  processing time: 0.01s\n\
  ok (all-traces): verified (1 steps)\n\
EOF\n"
        );
        write_mock_script(label, &body)
    };

    for (label, analyzed_lines) in [
        ("other_file", "analyzed: /tmp/OTHER_UNRELATED.spthy"),
        ("suffix_spoof", "analyzed: /tmp/other_model.spthy"),
        ("missing_analyzed", ""),
        (
            "duplicate_analyzed",
            "analyzed: /tmp/OTHER.spthy\nanalyzed: /tmp/dir/model.spthy",
        ),
        ("other_dir_same_name", "analyzed: /tmp/fake_dir/model.spthy"),
    ] {
        let (dir, script) = mk_mock(label, analyzed_lines);
        let opts = TamarinRunOptions {
            binary_override: Some(script),
            timeout: Duration::from_secs(5),
            ..Default::default()
        };
        let report = run_tamarin(spthy, &expected, &opts).expect("run mock tamarin");
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(
            report.overall,
            OverallEngineStatus::UnknownInconclusive("Tamarin analyzed path mismatch".to_string()),
            "case `{label}` must fail closed on analyzed path mismatch"
        );
    }

    // Matching exact submitted path succeeds.
    let match_body = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo 'tamarin-prover 1.12.0, (C) test'
  exit 0
fi
last=""
for a in "$@"; do last="$a"; done
cat <<EOF
/* All wellformedness checks were successful. */
summary of summaries:

analyzed: $last

  processing time: 0.01s
  ok (all-traces): verified (1 steps)
EOF
"#;
    let (dir, script) = write_mock_script("matching_file", match_body);
    let opts = TamarinRunOptions {
        binary_override: Some(script),
        timeout: Duration::from_secs(5),
        ..Default::default()
    };
    let report = run_tamarin(spthy, &expected, &opts).expect("run matching mock");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(report.overall, OverallEngineStatus::Proved);
}

#[cfg(unix)]
#[test]
fn grandchild_holding_pipe_open_times_out_under_five_seconds() {
    let spthy = "theory Hang\nbegin\nend\n";
    let body = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo 'tamarin-prover 1.12.0, (C) test'
  exit 0
fi
sh -c 'sleep 10' &
sleep 10
"#;
    let (dir, script) = write_mock_script("grandchild_hang", body);
    let opts = TamarinRunOptions {
        binary_override: Some(script),
        timeout: Duration::from_millis(500),
        ..Default::default()
    };
    let start = Instant::now();
    let report = run_tamarin(spthy, &[], &opts).expect("timeout returns report, not hang");
    let elapsed = start.elapsed();
    let _ = std::fs::remove_dir_all(&dir);

    assert!(report.timed_out, "expected timed_out=true");
    assert!(
        matches!(report.overall, OverallEngineStatus::UnknownInconclusive(_)),
        "expected UnknownInconclusive on timeout, got {:?}",
        report.overall
    );
    assert!(
        elapsed < Duration::from_secs(5),
        "timeout cleanup blocked for {elapsed:?} (expected < 5s)"
    );
}

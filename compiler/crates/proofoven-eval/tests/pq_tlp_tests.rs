//! Integration tests for Post-Quantum Lattice Time-Lock Puzzle (`std.adv.LatticeTLP`).
//!
//! Covers:
//! - `setup(n?, q?)`, `lock(pp, msg, T, td?)`, `unlock(pp, puzzle)`, `trapdoor_unlock(pp, td, puzzle)`
//! - Exact typed message round-trips (`Bytes`, `Str`, `Int`, `Bool`)
//! - Exact agreement between sequential `unlock` and O(1) `trapdoor_unlock`
//! - Tamper detection (`body`, `tag`, `salt`, `T`, `seed_A`, `td_capsule`, wrong trapdoor) -> `Unit` (`None`)
//! - VM vs AST bit-for-bit parity under identical deterministic RNG seeds
//! - Performance separation at `T = 5000`: `trapdoor_unlock` dramatically faster than sequential `unlock`

use proofoven_eval::stdlib::call_builtin;
use proofoven_eval::stdlib::self_hosted::{
    list_self_hosted_modules, verify_all_modules_vm_compiled, with_mode, SelfHostedMode,
};
use proofoven_eval::{
    lookup_primitive_meta, roast_file, roast_file_ast_only, EvalOptions, EvalSession,
    SecurityStatus, Value,
};
use proofoven_syntax::parse;
use std::time::Instant;

fn make_session(seed: u64) -> EvalSession {
    EvalSession::new(EvalOptions {
        seed,
        ..Default::default()
    })
}

fn flip_first_byte(v: &Value) -> Value {
    let mut bs = v.as_bytes().expect("expected bytes value");
    assert!(!bs.is_empty(), "expected non-empty bytes");
    bs[0] ^= 0x01;
    Value::Bytes(bs)
}

#[test]
fn test_pq_tlp_setup_lock_unlock_and_trapdoor_all_types() {
    let mut s = make_session(0xA11CE_2026);

    // Default parameters (n = 32, q = 3329) and custom parameter sets
    for &(args, expected_n, expected_q) in &[
        (&[][..], 32i128, 3329i128),
        (&[Value::Int(16)][..], 16, 3329),
        (&[Value::Int(48), Value::Int(12289)][..], 48, 12289),
    ] {
        let setup_res = call_builtin("LatticeTLP.setup", args, &[], &mut s)
            .expect("LatticeTLP.setup should succeed");
        let Value::Tuple(pair) = setup_res else {
            panic!("expected (pp, td) tuple");
        };
        let (pp, td) = (pair[0].clone(), pair[1].clone());

        if let Value::Map(pm) = &pp {
            assert_eq!(pm.get("__type"), Some(&Value::Str("LatticeTLP_PP".into())));
            assert_eq!(pm.get("n"), Some(&Value::Int(expected_n)));
            assert_eq!(pm.get("q"), Some(&Value::Int(expected_q)));
        } else {
            panic!("expected pp Map");
        }
        if let Value::Map(tm) = &td {
            assert_eq!(tm.get("__type"), Some(&Value::Str("LatticeTLP_TD".into())));
            assert_eq!(tm.get("n"), Some(&Value::Int(expected_n)));
            assert_eq!(tm.get("q"), Some(&Value::Int(expected_q)));
        } else {
            panic!("expected td Map");
        }

        let messages = vec![
            Value::Bytes(b"post-quantum-timelock-payload".to_vec()),
            Value::Bytes(vec![]),
            Value::Str("Agrawal et al. 2024 Lattice TLP".to_string()),
            Value::Int(0),
            Value::Int(42),
            Value::Int(-987_654_321_012_345i128),
            Value::Bool(true),
            Value::Bool(false),
        ];

        for (idx, msg) in messages.into_iter().enumerate() {
            let t = Value::Int(5 + (idx as i128) * 7);

            // 1) Locked WITH trapdoor -> both unlock and trapdoor_unlock recover exact msg
            let pz_td = call_builtin(
                "LatticeTLP.lock",
                &[pp.clone(), msg.clone(), t.clone(), td.clone()],
                &[],
                &mut s,
            )
            .expect("lock with td should succeed");

            let opened_seq = call_builtin("LatticeTLP.unlock", &[pp.clone(), pz_td.clone()], &[], &mut s)
                .expect("unlock should succeed");
            let opened_td = call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp.clone(), td.clone(), pz_td.clone()],
                &[],
                &mut s,
            )
            .expect("trapdoor_unlock should succeed");

            assert_eq!(opened_seq, msg, "sequential unlock mismatch for msg #{idx}");
            assert_eq!(opened_td, msg, "trapdoor_unlock mismatch for msg #{idx}");
            assert_eq!(opened_seq, opened_td, "unlock != trapdoor_unlock for msg #{idx}");

            // 2) Locked WITHOUT trapdoor -> unlock succeeds, trapdoor_unlock returns Unit (None)
            let pz_no_td = call_builtin(
                "LatticeTLP.lock",
                &[pp.clone(), msg.clone(), t.clone()],
                &[],
                &mut s,
            )
            .expect("lock without td should succeed");

            let opened_seq2 =
                call_builtin("LatticeTLP.unlock", &[pp.clone(), pz_no_td.clone()], &[], &mut s)
                    .expect("unlock without td should succeed");
            let opened_td2 = call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp.clone(), td.clone(), pz_no_td.clone()],
                &[],
                &mut s,
            )
            .expect("trapdoor_unlock on no-td puzzle should return Unit");

            assert_eq!(opened_seq2, msg);
            assert_eq!(opened_td2, Value::Unit);
        }
    }
}

#[test]
fn test_pq_tlp_tamper_and_wrong_trapdoor_return_unit() {
    let mut s = make_session(0xB0B_5EED);
    let Value::Tuple(pair1) =
        call_builtin("LatticeTLP.setup", &[Value::Int(16), Value::Int(3329)], &[], &mut s)
            .unwrap()
    else {
        unreachable!()
    };
    let (pp1, td1) = (pair1[0].clone(), pair1[1].clone());

    let Value::Tuple(pair2) =
        call_builtin("LatticeTLP.setup", &[Value::Int(16), Value::Int(3329)], &[], &mut s)
            .unwrap()
    else {
        unreachable!()
    };
    let (pp2, td2) = (pair2[0].clone(), pair2[1].clone());

    let msg = Value::Str("sealed-auction-bid-9999".to_string());
    let puzzle = call_builtin(
        "LatticeTLP.lock",
        &[pp1.clone(), msg.clone(), Value::Int(25), td1.clone()],
        &[],
        &mut s,
    )
    .unwrap();

    // Baseline check
    assert_eq!(
        call_builtin("LatticeTLP.unlock", &[pp1.clone(), puzzle.clone()], &[], &mut s).unwrap(),
        msg
    );
    assert_eq!(
        call_builtin(
            "LatticeTLP.trapdoor_unlock",
            &[pp1.clone(), td1.clone(), puzzle.clone()],
            &[],
            &mut s,
        )
        .unwrap(),
        msg
    );

    let Value::Map(base_pz) = &puzzle else {
        panic!("expected puzzle Map");
    };

    // 1) Tamper body -> both unlock and trapdoor_unlock return Unit
    {
        let mut p = base_pz.clone();
        p.insert("body".into(), flip_first_byte(p.get("body").unwrap()));
        let bad = Value::Map(p);
        assert_eq!(
            call_builtin("LatticeTLP.unlock", &[pp1.clone(), bad.clone()], &[], &mut s).unwrap(),
            Value::Unit
        );
        assert_eq!(
            call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp1.clone(), td1.clone(), bad],
                &[],
                &mut s,
            )
            .unwrap(),
            Value::Unit
        );
    }

    // 2) Tamper tag -> both return Unit
    {
        let mut p = base_pz.clone();
        p.insert("tag".into(), flip_first_byte(p.get("tag").unwrap()));
        let bad = Value::Map(p);
        assert_eq!(
            call_builtin("LatticeTLP.unlock", &[pp1.clone(), bad.clone()], &[], &mut s).unwrap(),
            Value::Unit
        );
        assert_eq!(
            call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp1.clone(), td1.clone(), bad],
                &[],
                &mut s,
            )
            .unwrap(),
            Value::Unit
        );
    }

    // 3) Tamper salt -> both return Unit
    {
        let mut p = base_pz.clone();
        p.insert("salt".into(), flip_first_byte(p.get("salt").unwrap()));
        let bad = Value::Map(p);
        assert_eq!(
            call_builtin("LatticeTLP.unlock", &[pp1.clone(), bad.clone()], &[], &mut s).unwrap(),
            Value::Unit
        );
        assert_eq!(
            call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp1.clone(), td1.clone(), bad],
                &[],
                &mut s,
            )
            .unwrap(),
            Value::Unit
        );
    }

    // 4) Tamper T -> both return Unit
    {
        let mut p = base_pz.clone();
        p.insert("T".into(), Value::Int(26));
        let bad = Value::Map(p);
        assert_eq!(
            call_builtin("LatticeTLP.unlock", &[pp1.clone(), bad.clone()], &[], &mut s).unwrap(),
            Value::Unit
        );
        assert_eq!(
            call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp1.clone(), td1.clone(), bad],
                &[],
                &mut s,
            )
            .unwrap(),
            Value::Unit
        );
    }

    // 5) Tamper td_capsule.b_lwe (outside ternary error window) -> trapdoor_unlock returns Unit
    {
        let mut p = base_pz.clone();
        if let Some(Value::Map(mut cap)) = p.get("td_capsule").cloned() {
            let orig_b = cap.get("b_lwe").unwrap().as_i128().unwrap();
            cap.insert("b_lwe".into(), Value::Int((orig_b + 500) % 3329));
            p.insert("td_capsule".into(), Value::Map(cap));
        }
        let bad = Value::Map(p);
        assert_eq!(
            call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp1.clone(), td1.clone(), bad],
                &[],
                &mut s,
            )
            .unwrap(),
            Value::Unit
        );
    }

    // 6) Wrong trapdoor td2 or wrong pp2 -> returns Unit
    assert_eq!(
        call_builtin(
            "LatticeTLP.trapdoor_unlock",
            &[pp1.clone(), td2.clone(), puzzle.clone()],
            &[],
            &mut s,
        )
        .unwrap(),
        Value::Unit
    );
    assert_eq!(
        call_builtin("LatticeTLP.unlock", &[pp2.clone(), puzzle.clone()], &[], &mut s).unwrap(),
        Value::Unit
    );

    // 7) Forged trapdoor with mutated secret vector s -> rejected by pk_commit check
    {
        let Value::Map(mut bad_td) = td1.clone() else {
            unreachable!()
        };
        if let Some(Value::List(mut sv)) = bad_td.get("s").cloned() {
            let cur = sv[0].as_i128().unwrap();
            sv[0] = Value::Int(if cur == 1 { -1 } else { 1 });
            bad_td.insert("s".into(), Value::List(sv));
        }
        assert_eq!(
            call_builtin(
                "LatticeTLP.trapdoor_unlock",
                &[pp1.clone(), Value::Map(bad_td), puzzle.clone()],
                &[],
                &mut s,
            )
            .unwrap(),
            Value::Unit
        );
    }
}

#[test]
fn test_pq_tlp_vm_vs_ast_exact_parity_and_namespaces() {
    let src = r#"
level L1
import std.adv.{LatticeTLP, PQ_TLP}

fn run_demo():
  (pp, td) = std.adv.LatticeTLP.setup(24, 3329)
  pz1 = LatticeTLP.lock(pp, "quantum-safe-secret", 40, td)
  m1_seq = LatticeTLP.unlock(pp, pz1)
  m1_td  = std.adv.LatticeTLP.trapdoor_unlock(pp, td, pz1)

  pz2 = PQ_TLP.lock(pp, 133742, 25)
  m2_seq = PQ_TLP.unlock(pp, pz2)
  m2_td  = PQ_TLP.trapdoor_unlock(pp, td, pz2)

  return (m1_seq, m1_td, m2_seq, m2_td, pz1.salt, pz1.tag)

res = run_demo()
"#;
    let ast = parse(src).expect("demo .oven script should parse");
    let opts = EvalOptions {
        seed: 0xDEAD_BEEF_1234,
        ..Default::default()
    };

    let r_vm = roast_file(&ast, opts.clone()).expect("VM execution should succeed");
    let r_ast = roast_file_ast_only(&ast, opts.clone()).expect("AST execution should succeed");
    let r_ref = with_mode(SelfHostedMode::RustReference, || {
        roast_file(&ast, opts.clone()).expect("RustReference execution should succeed")
    });

    assert_eq!(r_vm.last_value, r_ast.last_value, "VM != AST parity mismatch");
    assert_eq!(r_vm.last_value, r_ref.last_value, "SelfHosted != RustReference mismatch");

    let Value::Tuple(items) = r_vm.last_value else {
        panic!("expected tuple result");
    };
    assert_eq!(items[0], Value::Str("quantum-safe-secret".into()));
    assert_eq!(items[1], Value::Str("quantum-safe-secret".into()));
    assert_eq!(items[2], Value::Int(133742));
    assert_eq!(items[3], Value::Unit);
}

#[test]
fn test_pq_tlp_t5000_trapdoor_dramatically_faster_than_unlock() {
    let mut s = make_session(0x5000_713E);
    let Value::Tuple(pair) =
        call_builtin("LatticeTLP.setup", &[Value::Int(32), Value::Int(3329)], &[], &mut s)
            .unwrap()
    else {
        unreachable!()
    };
    let (pp, td) = (pair[0].clone(), pair[1].clone());
    let msg = Value::Bytes(b"T=5000 lattice time-lock benchmark message".to_vec());

    let puzzle = call_builtin(
        "LatticeTLP.lock",
        &[pp.clone(), msg.clone(), Value::Int(5000), td.clone()],
        &[],
        &mut s,
    )
    .expect("T=5000 lock should succeed");

    // Warmup both paths once to eliminate one-time module compilation cost
    assert_eq!(
        call_builtin("LatticeTLP.unlock", &[pp.clone(), puzzle.clone()], &[], &mut s).unwrap(),
        msg
    );
    assert_eq!(
        call_builtin(
            "LatticeTLP.trapdoor_unlock",
            &[pp.clone(), td.clone(), puzzle.clone()],
            &[],
            &mut s,
        )
        .unwrap(),
        msg
    );

    const RUNS: usize = 5;
    let t_seq_start = Instant::now();
    for _ in 0..RUNS {
        let out = call_builtin("LatticeTLP.unlock", &[pp.clone(), puzzle.clone()], &[], &mut s)
            .unwrap();
        assert_eq!(out, msg);
    }
    let seq_elapsed = t_seq_start.elapsed();

    let t_td_start = Instant::now();
    for _ in 0..RUNS {
        let out = call_builtin(
            "LatticeTLP.trapdoor_unlock",
            &[pp.clone(), td.clone(), puzzle.clone()],
            &[],
            &mut s,
        )
        .unwrap();
        assert_eq!(out, msg);
    }
    let td_elapsed = t_td_start.elapsed();

    let speedup = seq_elapsed.as_secs_f64() / td_elapsed.as_secs_f64().max(1e-9);
    eprintln!(
        "LatticeTLP (n=32, T=5000, {RUNS} runs): unlock={:?}, trapdoor_unlock={:?}, speedup={speedup:.1}x",
        seq_elapsed, td_elapsed
    );
    assert!(
        td_elapsed * 5 < seq_elapsed,
        "expected trapdoor_unlock ({td_elapsed:?}) to be >5x faster than sequential unlock ({seq_elapsed:?}) at T=5000 (got {speedup:.1}x)"
    );
}

#[test]
fn test_pq_tlp_module_and_metadata_registration() {
    let mods = list_self_hosted_modules();
    assert_eq!(mods.len(), 13);
    let pq = mods
        .iter()
        .find(|m| m.file_name == "pq_tlp.oven")
        .expect("pq_tlp.oven must be registered in list_self_hosted_modules()");
    assert!(pq.source.is_ascii(), "pq_tlp.oven must be 100% keyboard ASCII");
    assert!(pq.source.contains("theorem lattice_tlp_pq_security"));

    let compiled_fns =
        verify_all_modules_vm_compiled().expect("all 13 stdlib modules must compile to VM bytecode");
    assert!(compiled_fns >= 100);

    let meta = lookup_primitive_meta("LatticeTLP").expect("LatticeTLP metadata missing");
    assert_eq!(meta.namespace, "std.adv");
    assert_eq!(meta.status, SecurityStatus::Secure);
    assert_eq!(lookup_primitive_meta("std.adv.LatticeTLP"), Some(meta));
}

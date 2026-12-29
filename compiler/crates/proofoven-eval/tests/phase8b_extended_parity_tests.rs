#![forbid(unsafe_code)]

//! Phase 8b: Exhaustive 1-to-1 Parity, Error-Semantics, Concurrency & Performance Suite
//! covering all 22 newly migrated Layer-1 `.oven` primitives across the 4 new modules:
//!   - `frontier_advanced.oven`: `FROST`, `IPFE`, `ABE`, `PuncturedPRF`, `iO`, `PathORAM`
//!   - `zk_and_helpers.oven`: `SigmaBullets`, `ZKP`, `merkle_root`, `goldreich_levin_bit`
//!   - `classical.oven`: `std.classical.{Caesar, Vigenere, Affine, Substitution, Hill, OTP, RailFence}`
//!   - `legacy_modes.oven`: `std.legacy.{DoubleDES, TripleDES, AES_ECB, AES_CBC_NoMAC, CBC_MAC, TextbookRSA}`

use num_bigint::BigInt;
use proofoven_eval::stdlib::self_hosted::{
    list_self_hosted_modules, verify_all_modules_vm_compiled, with_mode, SelfHostedMode,
};
use proofoven_eval::stdlib::{call_builtin, values_equal};
use proofoven_eval::{EvalOptions, EvalSession, Value};
use std::collections::BTreeMap;
use std::time::Instant;

fn legacy_args_as_named(
    builtin: &str,
    args: &[Value],
) -> Option<Vec<(String, Value)>> {
    let spec = proofoven_ir::stdlib_api::lookup_arg_order(builtin)?;
    if args.len() != spec.current_params.len() {
        return None;
    }
    let mut named = Vec::with_capacity(args.len());
    for (name, value) in spec.current_params.iter().zip(args.iter()) {
        let canonical = proofoven_ir::stdlib_api::canonical_named_param(spec, name)?;
        named.push((canonical.to_string(), value.clone()));
    }
    Some(named)
}

// ---------------------------------------------------------------------------
// Deterministic xorshift64 PRNG & 3-Way Differential Parity Helpers
// ---------------------------------------------------------------------------

struct Rng64(u64);

impl Rng64 {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let w = self.next_u64().to_le_bytes();
            let take = (len - out.len()).min(8);
            out.extend_from_slice(&w[..take]);
        }
        out
    }

    fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + (self.next_u64() as usize) % (hi - lo)
    }
}

/// Assert 3-way bit-exact parity for a single builtin call across:
/// - Self-Hosted `.oven` (VM)
/// - Self-Hosted `.oven` (AST)
/// - Prior Rust Reference (VM)
///
/// Checks both `Ok(v)` bit-for-bit equality AND `Err(_)` rejection parity!
fn assert_3way_call_named(
    label: &str,
    builtin: &str,
    args: &[Value],
    named: &[(String, Value)],
    seed: u64,
) -> Result<Value, String> {
    let opts = EvalOptions {
        seed,
        ..Default::default()
    };

    let res_vm = with_mode(SelfHostedMode::SelfHosted, || {
        let mut s = EvalSession::new(opts.clone()).with_vm(true);
        call_builtin(builtin, args, named, &mut s)
    });
    let res_ast = with_mode(SelfHostedMode::SelfHosted, || {
        let mut s = EvalSession::new(opts.clone()).with_vm(false);
        call_builtin(builtin, args, named, &mut s)
    });
    let res_ref = with_mode(SelfHostedMode::RustReference, || {
        let mut s = EvalSession::new(opts).with_vm(true);
        call_builtin(builtin, args, named, &mut s)
    });

    match (&res_vm, &res_ast, &res_ref) {
        (Ok(v_vm), Ok(v_ast), Ok(v_ref)) => {
            assert!(
                values_equal(v_vm, v_ref),
                "[{label}] {builtin}: SelfHosted(VM) != RustRef\n  VM : {v_vm:?}\n  Ref: {v_ref:?}"
            );
            assert!(
                values_equal(v_ast, v_ref),
                "[{label}] {builtin}: SelfHosted(AST) != RustRef\n  AST: {v_ast:?}\n  Ref: {v_ref:?}"
            );
            assert!(
                values_equal(v_vm, v_ast),
                "[{label}] {builtin}: SelfHosted(VM) != SelfHosted(AST)\n  VM : {v_vm:?}\n  AST: {v_ast:?}"
            );
        }
        (Err(e_vm), Err(e_ast), Err(_e_ref)) => {
            assert_eq!(
                e_vm, e_ast,
                "[{label}] {builtin}: SelfHosted VM vs AST error diverged:\n  VM : {e_vm}\n  AST: {e_ast}"
            );
        }
        _ => {
            panic!(
                "[{label}] {builtin}: Ok/Err mismatch!\n  VM : {res_vm:?}\n  AST: {res_ast:?}\n  Ref: {res_ref:?}"
            );
        }
    }
    res_vm
}

fn assert_3way_call(
    label: &str,
    builtin: &str,
    args: &[Value],
    seed: u64,
) -> Result<Value, String> {
    if let Some(named) = legacy_args_as_named(builtin, args) {
        assert_3way_call_named(label, builtin, &[], &named, seed)
    } else {
        assert_3way_call_named(label, builtin, args, &[], seed)
    }
}

fn assert_3way_err(label: &str, builtin: &str, args: &[Value]) {
    let res = assert_3way_call(label, builtin, args, 777);
    assert!(
        res.is_err(),
        "[{label}] {builtin}: expected Err in all 3 engines, got Ok({res:?})"
    );
}

fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..n {
            cur.push(i);
            rec(i + 1, n, k, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::new();
    rec(0, n, k, &mut cur, &mut out);
    out
}

fn flip_first_byte(v: &Value) -> Value {
    let mut bs = v.as_bytes().expect("expected bytes");
    if let Some(b) = bs.first_mut() {
        *b ^= 0x01;
    }
    Value::Bytes(bs)
}

// ===========================================================================
// 1. Module Registration, ASCII Hygiene & VM Bytecode Verification
// ===========================================================================

#[test]
fn test_phase8b_module_metadata_and_vm_compilation() {
    let mods = list_self_hosted_modules();
    let expected = [
        "frontier_advanced.oven",
        "zk_and_helpers.oven",
        "classical.oven",
        "legacy_modes.oven",
    ];
    for fname in expected {
        let spec = mods
            .iter()
            .find(|m| m.file_name == fname)
            .unwrap_or_else(|| panic!("missing embedded module {fname}"));
        assert!(spec.source.is_ascii(), "{fname} must be 100% ASCII");
        assert!(
            spec.source.contains("theorem "),
            "{fname} must contain inline L3 theorem"
        );
        assert!(
            !spec.exported_primitives.is_empty(),
            "{fname} must export primitives"
        );
    }
    let compiled = verify_all_modules_vm_compiled()
        .expect("all embedded .oven stdlib functions must compile to VM bytecode");
    assert!(
        compiled >= 80,
        "expected >= 80 compiled VM functions across all 12 modules, got {compiled}"
    );
}

// ===========================================================================
// 2. FROST 3-Way Parity (`(2,3)`, `(3,5)`, `(5,8)`, subsets, unsorted comms)
// ===========================================================================

#[test]
fn test_phase8b_parity_frost() {
    let mut checks = 0usize;

    for (cfg_idx, &(t, n)) in [(2usize, 3usize), (3, 5), (5, 8)].iter().enumerate() {
        let base_seed = 10_000 + (cfg_idx as u64) * 1000;
        let Value::Tuple(kg) = assert_3way_call(
            &format!("frost_keygen_{t}_{n}"),
            "FROST.keygen",
            &[Value::Int(t as i128), Value::Int(n as i128)],
            base_seed,
        )
        .unwrap() else {
            panic!("FROST.keygen must return tuple");
        };
        let group_pk = kg[0].clone();
        let Value::List(shares) = kg[1].clone() else {
            panic!("FROST.keygen shares must be list");
        };
        assert_eq!(shares.len(), n);
        checks += 1;

        // Subset list: ALL subsets for (2,3) and (3,5); 4 representative subsets for (5,8)
        let subsets: Vec<Vec<usize>> = if n <= 5 {
            combinations(n, t)
        } else {
            vec![
                vec![0, 1, 2, 3, 4],
                vec![3, 4, 5, 6, 7],
                vec![0, 2, 4, 6, 7],
                vec![1, 2, 5, 6, 7],
            ]
        };

        for (sub_idx, subset) in subsets.iter().enumerate() {
            let mut nonces_list = Vec::with_capacity(t);
            let mut comms_list = Vec::with_capacity(t);
            for (k, &signer_idx) in subset.iter().enumerate() {
                let Value::Tuple(nc) = assert_3way_call(
                    &format!("frost_{t}_{n}_nc_{sub_idx}_{k}"),
                    "FROST.nonce_commit",
                    &[shares[signer_idx].clone()],
                    base_seed + 100 + (sub_idx as u64) * 16 + (k as u64),
                )
                .unwrap() else {
                    panic!("FROST.nonce_commit must return tuple");
                };
                nonces_list.push(nc[0].clone());
                comms_list.push(nc[1].clone());
                checks += 1;
            }

            // Deliberately test UNSORTED `all_comms` order (reversed / rotated)
            let mut unsorted_comms = comms_list.clone();
            unsorted_comms.reverse();
            if unsorted_comms.len() >= 3 {
                unsorted_comms.rotate_left(1);
            }
            let all_comms_val = Value::List(unsorted_comms);
            let msg = Value::Bytes(format!("frost-msg-{t}-{n}-{sub_idx}").into_bytes());

            let mut partial_sigs = Vec::with_capacity(t);
            for (k, &signer_idx) in subset.iter().enumerate() {
                let ps = assert_3way_call(
                    &format!("frost_{t}_{n}_sign_{sub_idx}_{k}"),
                    "FROST.sign_share",
                    &[
                        shares[signer_idx].clone(),
                        nonces_list[k].clone(),
                        all_comms_val.clone(),
                        msg.clone(),
                    ],
                    base_seed + 500 + k as u64,
                )
                .unwrap();
                partial_sigs.push(ps);
                checks += 1;
            }

            let sig = assert_3way_call(
                &format!("frost_{t}_{n}_agg_{sub_idx}"),
                "FROST.aggregate",
                &[
                    all_comms_val.clone(),
                    Value::List(partial_sigs.clone()),
                    msg.clone(),
                ],
                1,
            )
            .unwrap();
            checks += 1;

            // Also verify aggregating raw integer z_i values matches
            if sub_idx == 0 {
                let raw_zs: Vec<Value> = partial_sigs
                    .iter()
                    .map(|p| {
                        let Value::Map(m) = p else { unreachable!() };
                        m.get("z_i").unwrap().clone()
                    })
                    .collect();
                let sig_raw = assert_3way_call(
                    &format!("frost_{t}_{n}_agg_raw"),
                    "FROST.aggregate",
                    &[all_comms_val.clone(), Value::List(raw_zs), msg.clone()],
                    1,
                )
                .unwrap();
                assert!(values_equal(&sig, &sig_raw));
                checks += 1;
            }

            // Valid verify
            let ok = assert_3way_call(
                &format!("frost_{t}_{n}_verify_ok_{sub_idx}"),
                "FROST.verify",
                &[group_pk.clone(), msg.clone(), sig.clone()],
                1,
            )
            .unwrap();
            assert_eq!(ok, Value::Bool(true));
            checks += 1;

            // Negative verification checks on first subset per config
            if sub_idx == 0 {
                // Forged message
                let forged_msg = Value::Bytes(b"forged-frost-message".to_vec());
                let bad_msg = assert_3way_call(
                    &format!("frost_{t}_{n}_verify_forged_msg"),
                    "FROST.verify",
                    &[group_pk.clone(), forged_msg, sig.clone()],
                    1,
                )
                .unwrap();
                assert_eq!(bad_msg, Value::Bool(false));

                // Wrong group_pk (use participant 0's share pk instead)
                let Value::Map(sh0) = &shares[0] else {
                    unreachable!()
                };
                let wrong_pk = sh0.get("pk").unwrap().clone();
                let bad_pk = assert_3way_call(
                    &format!("frost_{t}_{n}_verify_wrong_pk"),
                    "FROST.verify",
                    &[wrong_pk, msg.clone(), sig.clone()],
                    1,
                )
                .unwrap();
                assert_eq!(bad_pk, Value::Bool(false));

                // Tampered R (swap R with group_pk)
                let Value::Tuple(sig_parts) = &sig else {
                    unreachable!()
                };
                let tampered_r = Value::Tuple(vec![group_pk.clone(), sig_parts[1].clone()]);
                let bad_r = assert_3way_call(
                    &format!("frost_{t}_{n}_verify_tampered_r"),
                    "FROST.verify",
                    &[group_pk.clone(), msg.clone(), tampered_r],
                    1,
                )
                .unwrap();
                assert_eq!(bad_r, Value::Bool(false));

                // Tampered z (+1)
                let z_tampered = match &sig_parts[1] {
                    Value::BigInt(bi) => Value::BigInt(bi + BigInt::from(1)),
                    Value::Int(i) => Value::Int(i + 1),
                    other => panic!("unexpected z type: {other:?}"),
                };
                let tampered_z = Value::Tuple(vec![sig_parts[0].clone(), z_tampered]);
                let bad_z = assert_3way_call(
                    &format!("frost_{t}_{n}_verify_tampered_z"),
                    "FROST.verify",
                    &[group_pk.clone(), msg.clone(), tampered_z],
                    1,
                )
                .unwrap();
                assert_eq!(bad_z, Value::Bool(false));

                // Non-point pk and malformed sig
                let bad_nonpt = assert_3way_call(
                    &format!("frost_{t}_{n}_verify_nonpt"),
                    "FROST.verify",
                    &[Value::Int(42), msg.clone(), sig.clone()],
                    1,
                )
                .unwrap();
                assert_eq!(bad_nonpt, Value::Bool(false));

                let bad_sig_shape = assert_3way_call(
                    &format!("frost_{t}_{n}_verify_bad_shape"),
                    "FROST.verify",
                    &[group_pk.clone(), msg.clone(), Value::Str("not-a-sig".into())],
                    1,
                )
                .unwrap();
                assert_eq!(bad_sig_shape, Value::Bool(false));
                checks += 6;
            }
        }
    }
    println!("FROST 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 3. IPFE 3-Way Parity (`dim=1, 4, 16`, pos/zero/neg & `[-100000, 100000]`)
// ===========================================================================

#[test]
fn test_phase8b_parity_ipfe() {
    let mut checks = 0usize;

    let cases: Vec<(usize, Vec<(Vec<i128>, Vec<i128>, i128)>)> = vec![
        (
            1,
            vec![
                (vec![0], vec![42], 0),
                (vec![7], vec![9], 63),
                (vec![-500], vec![200], -100_000),
                (vec![500], vec![200], 100_000),
                (vec![99_999], vec![1], 99_999),
                (vec![-99_999], vec![1], -99_999),
            ],
        ),
        (
            4,
            vec![
                (vec![1, 2, 3, 4], vec![5, 6, 7, 8], 70),
                (vec![10, -20, 30, -40], vec![4, 2, 0, 0], 0),
                (vec![-100, -200, -300, -400], vec![10, 20, 30, 40], -30_000),
                (vec![1000, 500, -250, 249], vec![50, 100, 0, 0], 100_000),
                (vec![-1000, -500, 1, 0], vec![50, 100, 1, 999], -99_999),
            ],
        ),
        (
            16,
            vec![
                (
                    (1..=16).collect(),
                    vec![1; 16],
                    136,
                ),
                (
                    vec![1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8],
                    vec![10; 16],
                    0,
                ),
                (
                    vec![-500; 16],
                    vec![12; 16],
                    -96_000,
                ),
            ],
        ),
    ];

    for (dim_idx, (dim, vecs)) in cases.into_iter().enumerate() {
        let base_seed = 20_000 + (dim_idx as u64) * 500;
        let Value::Tuple(kp) = assert_3way_call(
            &format!("ipfe_setup_{dim}"),
            "IPFE.setup",
            &[Value::Int(dim as i128)],
            base_seed,
        )
        .unwrap() else {
            unreachable!()
        };
        let (pk, msk) = (kp[0].clone(), kp[1].clone());
        checks += 1;

        for (i, (x, y, expected)) in vecs.into_iter().enumerate() {
            let x_val = Value::List(x.into_iter().map(Value::Int).collect());
            let y_val = Value::List(y.into_iter().map(Value::Int).collect());

            let sk_y = assert_3way_call(
                &format!("ipfe_kg_{dim}_{i}"),
                "IPFE.keygen",
                &[msk.clone(), y_val],
                1,
            )
            .unwrap();
            let ct = assert_3way_call(
                &format!("ipfe_enc_{dim}_{i}"),
                "IPFE.encrypt",
                &[pk.clone(), x_val],
                base_seed + 10 + i as u64,
            )
            .unwrap();
            let dec = assert_3way_call(
                &format!("ipfe_dec_{dim}_{i}"),
                "IPFE.decrypt",
                &[sk_y, ct],
                1,
            )
            .unwrap();
            assert_eq!(dec, Value::Int(expected));
            checks += 3;
        }
    }
    println!("IPFE 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 4. ABE 3-Way Parity (Unicode, thresholds 1..=m, collusion, tampering)
// ===========================================================================

#[test]
fn test_phase8b_parity_abe() {
    let mut checks = 0usize;

    let Value::Tuple(kp) =
        assert_3way_call("abe_setup", "ABE.setup", &[], 30_000).unwrap()
    else {
        unreachable!()
    };
    let (pk, msk) = (kp[0].clone(), kp[1].clone());
    checks += 1;

    let policy_attrs = vec![
        Value::Str("role:engineer".into()),
        Value::Str("dept:crypto".into()),
        Value::Str("角色:管理員".into()),
        Value::Str("sécurité:niveau-3".into()),
    ];
    let policy_val = Value::List(policy_attrs.clone());

    // Overlapping, disjoint, and partial user keys (including Unicode)
    let sk_full = assert_3way_call(
        "abe_kg_full",
        "ABE.keygen",
        &[msk.clone(), policy_val.clone()],
        30_001,
    )
    .unwrap();
    let sk_alice = assert_3way_call(
        "abe_kg_alice",
        "ABE.keygen",
        &[
            msk.clone(),
            Value::List(vec![
                Value::Str("role:engineer".into()),
                Value::Str("dept:crypto".into()),
            ]),
        ],
        30_002,
    )
    .unwrap();
    let sk_bob = assert_3way_call(
        "abe_kg_bob",
        "ABE.keygen",
        &[
            msk.clone(),
            Value::List(vec![
                Value::Str("角色:管理員".into()),
                Value::Str("sécurité:niveau-3".into()),
            ]),
        ],
        30_003,
    )
    .unwrap();
    let sk_disjoint = assert_3way_call(
        "abe_kg_disjoint",
        "ABE.keygen",
        &[
            msk.clone(),
            Value::List(vec![
                Value::Str("role:guest".into()),
                Value::Str("dept:marketing".into()),
            ]),
        ],
        30_004,
    )
    .unwrap();
    checks += 4;

    // Test thresholds 1..=4 with Bytes, Str, Int, Bool payloads
    let payloads = [
        Value::Bytes(b"binary-secret-payload".to_vec()),
        Value::Str("Top Secret: 秘密メッセージ".into()),
        Value::Int(-123456789),
        Value::Bool(true),
    ];

    for thr in 1..=4usize {
        let msg = payloads[thr - 1].clone();
        let ct = assert_3way_call(
            &format!("abe_enc_t{thr}"),
            "ABE.encrypt",
            &[
                pk.clone(),
                policy_val.clone(),
                Value::Int(thr as i128),
                msg.clone(),
            ],
            30_100 + thr as u64,
        )
        .unwrap();

        // Full user always succeeds
        let dec_full = assert_3way_call(
            &format!("abe_dec_full_t{thr}"),
            "ABE.decrypt",
            &[sk_full.clone(), ct.clone()],
            1,
        )
        .unwrap();
        assert!(values_equal(&dec_full, &msg));

        // Disjoint user always fails (Unit)
        let dec_disj = assert_3way_call(
            &format!("abe_dec_disj_t{thr}"),
            "ABE.decrypt",
            &[sk_disjoint.clone(), ct.clone()],
            1,
        )
        .unwrap();
        assert_eq!(dec_disj, Value::Unit);

        // Alice (2 attrs) succeeds iff thr <= 2
        let dec_alice = assert_3way_call(
            &format!("abe_dec_alice_t{thr}"),
            "ABE.decrypt",
            &[sk_alice.clone(), ct.clone()],
            1,
        )
        .unwrap();
        if thr <= 2 {
            assert!(values_equal(&dec_alice, &msg));
        } else {
            assert_eq!(dec_alice, Value::Unit);
        }

        // Bob (2 Unicode attrs) succeeds iff thr <= 2
        let dec_bob = assert_3way_call(
            &format!("abe_dec_bob_t{thr}"),
            "ABE.decrypt",
            &[sk_bob.clone(), ct.clone()],
            1,
        )
        .unwrap();
        if thr <= 2 {
            assert!(values_equal(&dec_bob, &msg));
        } else {
            assert_eq!(dec_bob, Value::Unit);
        }
        checks += 5;

        // Collusion resistance test at threshold=3: Alice (2 attrs) + Bob (2 attrs) union has 4 >= 3,
        // yet splicing Bob's attr_keys into Alice's SK MUST FAIL (different user randomizer r_u)!
        if thr == 3 {
            let (Value::Map(mut frank_sk), Value::Map(bob_sk)) = (sk_alice.clone(), sk_bob.clone())
            else {
                unreachable!()
            };
            let Value::Map(mut merged_aks) = frank_sk.get("attr_keys").unwrap().clone() else {
                unreachable!()
            };
            let Value::Map(bob_aks) = bob_sk.get("attr_keys").unwrap().clone() else {
                unreachable!()
            };
            for (k, v) in bob_aks {
                merged_aks.insert(k, v);
            }
            frank_sk.insert("attr_keys".into(), Value::Map(merged_aks));
            let dec_collude = assert_3way_call(
                "abe_dec_collusion_frankenstein",
                "ABE.decrypt",
                &[Value::Map(frank_sk), ct.clone()],
                1,
            )
            .unwrap();
            assert_eq!(dec_collude, Value::Unit, "collusion attack must fail");

            // Tampered ciphertext body, nonce, tag
            let Value::Map(ct_map) = &ct else {
                unreachable!()
            };
            for field in ["body", "nonce", "tag"] {
                let mut bad_ct = ct_map.clone();
                let flipped = flip_first_byte(bad_ct.get(field).unwrap());
                bad_ct.insert(field.into(), flipped);
                let dec_tamp = assert_3way_call(
                    &format!("abe_dec_tamper_{field}"),
                    "ABE.decrypt",
                    &[sk_full.clone(), Value::Map(bad_ct)],
                    1,
                )
                .unwrap();
                assert_eq!(dec_tamp, Value::Unit);
                checks += 1;
            }
            checks += 1;
        }
    }
    println!("ABE 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 5. PuncturedPRF 3-Way Parity (punctured point None + 30+ diverse inputs)
// ===========================================================================

#[test]
fn test_phase8b_parity_punctured_prf() {
    let mut checks = 0usize;

    let key = assert_3way_call("pprf_keygen", "PuncturedPRF.keygen", &[], 40_000).unwrap();
    assert_eq!(key.as_bytes().unwrap().len(), 32);
    checks += 1;

    let inputs: Vec<Value> = vec![
        Value::Int(0),
        Value::Int(1),
        Value::Int(-1),
        Value::Int(42),
        Value::Int(999_999_999_999),
        Value::Int(-123_456_789),
        Value::BigInt(BigInt::from(1u128 << 100) + BigInt::from(7)),
        Value::Str("".into()),
        Value::Str("alpha".into()),
        Value::Str("beta".into()),
        Value::Str("target-x-star".into()),
        Value::Str("unicode-🔑-π".into()),
        Value::Bytes(vec![]),
        Value::Bytes(vec![0x00]),
        Value::Bytes(vec![0xff; 32]),
        Value::Bytes(b"hello punctured prf".to_vec()),
        Value::Tuple(vec![Value::Int(1), Value::Str("a".into())]),
        Value::Tuple(vec![Value::Int(1), Value::Str("b".into())]),
        Value::Tuple(vec![Value::Bytes(vec![1, 2]), Value::Bool(true)]),
        Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3)]),
        Value::Bool(true),
        Value::Bool(false),
        Value::Int(100),
        Value::Int(101),
        Value::Int(102),
        Value::Int(103),
        Value::Int(104),
        Value::Int(105),
        Value::Str("extra-1".into()),
        Value::Str("extra-2".into()),
        Value::Str("extra-3".into()),
        Value::Bytes(vec![0xde, 0xad, 0xbe, 0xef]),
    ];

    // Pre-compute full eval on all 32 inputs
    let mut full_evals = Vec::with_capacity(inputs.len());
    for (i, x) in inputs.iter().enumerate() {
        let y = assert_3way_call(
            &format!("pprf_eval_{i}"),
            "PuncturedPRF.eval",
            &[key.clone(), x.clone()],
            1,
        )
        .unwrap();
        assert_eq!(y.as_bytes().unwrap().len(), 32);
        full_evals.push(y);
        checks += 1;
    }

    // Puncture at 3 distinct types: Int, Str, Tuple
    for &p_idx in &[3usize, 10, 16] {
        let x_star = &inputs[p_idx];
        let k_punct = assert_3way_call(
            &format!("pprf_puncture_{p_idx}"),
            "PuncturedPRF.puncture",
            &[key.clone(), x_star.clone()],
            1,
        )
        .unwrap();
        checks += 1;

        for (i, x) in inputs.iter().enumerate() {
            let y_p = assert_3way_call(
                &format!("pprf_eval_punct_{p_idx}_{i}"),
                "PuncturedPRF.eval_punctured",
                &[k_punct.clone(), x.clone()],
                1,
            )
            .unwrap();
            if i == p_idx {
                assert_eq!(y_p, Value::Unit, "punctured point must return None/Unit");
            } else {
                assert!(
                    values_equal(&y_p, &full_evals[i]),
                    "eval_punctured mismatch at input {i}"
                );
            }
            checks += 1;
        }
    }
    println!("PuncturedPRF 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 6. iO & Sahai-Waters PKE 3-Way Parity
// ===========================================================================

#[test]
fn test_phase8b_parity_io_and_sw_pke() {
    let mut checks = 0usize;

    // 6a. Map spec
    let mut m_spec = BTreeMap::new();
    m_spec.insert("0".into(), Value::Str("zero".into()));
    m_spec.insert("1".into(), Value::Str("one".into()));
    m_spec.insert("hello".into(), Value::Int(99));
    m_spec.insert("__meta".into(), Value::Str("ignored".into()));
    let map_circuit = Value::Map(m_spec.clone());

    // 6b. Nested `table` Map spec
    let mut nested_outer = BTreeMap::new();
    nested_outer.insert("table".into(), map_circuit.clone());
    let nested_circuit = Value::Map(nested_outer);

    // 6c. List of (k, v) tuples spec
    let tuple_list_circuit = Value::List(vec![
        Value::Tuple(vec![Value::Int(0), Value::Str("zero".into())]),
        Value::Tuple(vec![Value::Int(1), Value::Str("one".into())]),
        Value::Tuple(vec![Value::Str("hello".into()), Value::Int(99)]),
    ]);

    // 6d. Indexed List spec
    let indexed_list_circuit = Value::List(vec![
        Value::Str("zero".into()),
        Value::Str("one".into()),
        Value::Str("two".into()),
    ]);

    let obf_map = assert_3way_call(
        "io_obf_map",
        "iO.obfuscate",
        &[Value::Str("map-tag".into()), map_circuit.clone()],
        50_001,
    )
    .unwrap();
    let obf_nested = assert_3way_call(
        "io_obf_nested",
        "iO.obfuscate",
        &[Value::Str("nested-tag".into()), nested_circuit.clone()],
        50_002,
    )
    .unwrap();
    let obf_tlist = assert_3way_call(
        "io_obf_tlist",
        "iO.obfuscate",
        &[Value::Str("tlist-tag".into()), tuple_list_circuit.clone()],
        50_003,
    )
    .unwrap();
    let obf_ilist = assert_3way_call(
        "io_obf_ilist",
        "iO.obfuscate",
        &[Value::Str("ilist-tag".into()), indexed_list_circuit.clone()],
        50_004,
    )
    .unwrap();
    checks += 4;

    // Eval both obfuscated & raw circuits (hits + misses)
    let eval_cases: Vec<(&str, &Value, Value, Value)> = vec![
        ("obf_map_0", &obf_map, Value::Int(0), Value::Str("zero".into())),
        ("obf_map_str0", &obf_map, Value::Str("0".into()), Value::Str("zero".into())),
        ("obf_map_hello", &obf_map, Value::Str("hello".into()), Value::Int(99)),
        ("obf_map_miss", &obf_map, Value::Str("missing".into()), Value::Unit),
        ("raw_map_1", &map_circuit, Value::Int(1), Value::Str("one".into())),
        ("raw_nested_1", &nested_circuit, Value::Int(1), Value::Str("one".into())),
        ("obf_nested_hello", &obf_nested, Value::Str("hello".into()), Value::Int(99)),
        ("obf_tlist_1", &obf_tlist, Value::Int(1), Value::Str("one".into())),
        ("raw_tlist_hello", &tuple_list_circuit, Value::Str("hello".into()), Value::Int(99)),
        ("raw_tlist_miss", &tuple_list_circuit, Value::Int(77), Value::Unit),
        ("obf_ilist_2", &obf_ilist, Value::Int(2), Value::Str("two".into())),
        ("raw_ilist_1", &indexed_list_circuit, Value::Int(1), Value::Str("one".into())),
        ("raw_ilist_oob", &indexed_list_circuit, Value::Int(5), Value::Unit),
    ];
    for (lbl, circ, x, expected) in eval_cases {
        let got = assert_3way_call(lbl, "iO.eval", &[(*circ).clone(), x], 1).unwrap();
        assert!(values_equal(&got, &expected), "[{lbl}] expected {expected:?}, got {got:?}");
        checks += 1;
    }

    // check_equiv across List, Set, Int domains (equivalent & non-equivalent)
    let dom_list = Value::List(vec![Value::Int(0), Value::Int(1), Value::Str("hello".into())]);
    let dom_set = Value::Set(vec![Value::Int(0), Value::Int(1)]);
    assert_eq!(
        assert_3way_call("io_eq_list_true", "iO.check_equiv", &[obf_map.clone(), obf_tlist.clone(), dom_list], 1).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        assert_3way_call("io_eq_set_true", "iO.check_equiv", &[obf_map.clone(), obf_ilist.clone(), dom_set], 1).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        assert_3way_call("io_eq_int_true", "iO.check_equiv", &[obf_map.clone(), obf_nested.clone(), Value::Int(2)], 1).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        assert_3way_call("io_eq_int_false", "iO.check_equiv", &[obf_map.clone(), obf_ilist.clone(), Value::Int(3)], 1).unwrap(),
        Value::Bool(false)
    );
    checks += 4;

    // Sahai-Waters PKE: Bytes, Str, Int, Bool + tampered ciphertext -> None
    let Value::Tuple(sw_kp) =
        assert_3way_call("io_sw_kg", "iO.sw_pke_keygen", &[], 50_100).unwrap()
    else {
        unreachable!()
    };
    let (sw_pk, sw_sk) = (sw_kp[0].clone(), sw_kp[1].clone());
    let sw_msgs = [
        Value::Bytes(b"sw-pke-bytes-12345".to_vec()),
        Value::Str("Sahai-Waters iO PKE! 🚀".into()),
        Value::Int(-987_654_321),
        Value::Bool(false),
    ];
    for (i, msg) in sw_msgs.iter().enumerate() {
        let ct = assert_3way_call(
            &format!("io_sw_enc_{i}"),
            "iO.sw_pke_encrypt",
            &[sw_pk.clone(), msg.clone()],
            50_200 + i as u64,
        )
        .unwrap();
        let dec = assert_3way_call(
            &format!("io_sw_dec_{i}"),
            "iO.sw_pke_decrypt",
            &[sw_sk.clone(), ct.clone()],
            1,
        )
        .unwrap();
        assert!(values_equal(&dec, msg));
        checks += 2;

        if i == 0 {
            let Value::Map(ct_m) = &ct else {
                unreachable!()
            };
            for field in ["t", "body", "tag"] {
                let mut bad_ct = ct_m.clone();
                let flipped = flip_first_byte(bad_ct.get(field).unwrap());
                bad_ct.insert(field.into(), flipped);
                let dec_bad = assert_3way_call(
                    &format!("io_sw_dec_tamper_{field}"),
                    "iO.sw_pke_decrypt",
                    &[sw_sk.clone(), Value::Map(bad_ct)],
                    1,
                )
                .unwrap();
                assert_eq!(dec_bad, Value::Unit);
                checks += 1;
            }
        }
    }
    println!("iO & SW-PKE 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 7. PathORAM 3-Way Parity (`(1,2)`, `(8,4)`, `(32,4)`, 45+ mixed accesses)
// ===========================================================================

#[test]
fn test_phase8b_parity_path_oram() {
    let mut checks = 0usize;
    let mut rng = Rng64::new(0x0A4A_4000);

    for (cfg_idx, &(num_blocks, bucket_size, num_ops)) in
        [(1usize, 2usize, 6usize), (8, 4, 24), (32, 4, 48)].iter().enumerate()
    {
        let base_seed = 60_000 + (cfg_idx as u64) * 1000;
        let mut state = assert_3way_call(
            &format!("oram_init_{num_blocks}_{bucket_size}"),
            "PathORAM.init",
            &[Value::Int(num_blocks as i128), Value::Int(bucket_size as i128)],
            base_seed,
        )
        .unwrap();
        checks += 1;

        let mut model: Vec<Value> = vec![Value::Unit; num_blocks];

        for step in 0..num_ops {
            let addr = rng.range(0, num_blocks);
            let is_write = step < num_blocks.min(8) || (rng.next_u64() % 2 == 0);
            let op_str = match (is_write, step % 2 == 0) {
                (true, true) => "write",
                (true, false) => "WRITE",
                (false, true) => "read",
                (false, false) => "READ",
            };

            let (args, expected_val) = if is_write {
                let payload = match step % 3 {
                    0 => Value::Str(format!("blk-{addr}-step-{step}")),
                    1 => Value::Int((addr as i128) * 1000 + step as i128),
                    _ => Value::Bytes(rng.bytes(12)),
                };
                model[addr] = payload.clone();
                (
                    vec![
                        state.clone(),
                        Value::Str(op_str.into()),
                        Value::Int(addr as i128),
                        payload.clone(),
                    ],
                    payload,
                )
            } else {
                // Alternate 3-arg read and 4-arg read
                let mut a = vec![
                    state.clone(),
                    Value::Str(op_str.into()),
                    Value::Int(addr as i128),
                ];
                if step % 4 == 1 {
                    a.push(Value::Unit);
                }
                (a, model[addr].clone())
            };

            let Value::Tuple(res) = assert_3way_call(
                &format!("oram_{num_blocks}_{bucket_size}_step{step}_{op_str}"),
                "PathORAM.access",
                &args,
                base_seed + 10 + step as u64,
            )
            .unwrap() else {
                panic!("PathORAM.access must return 4-tuple");
            };
            assert_eq!(res.len(), 4);
            assert!(
                values_equal(&res[1], &expected_val),
                "PathORAM functional mismatch at addr={addr} step={step}: got {:?}, expected {:?}",
                res[1],
                expected_val
            );
            state = res[0].clone();
            checks += 1;
        }
    }
    println!("PathORAM 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 8. SigmaBullets & ZKP 3-Way Parity (Schnorr, Pedersen, IPA n=1..16)
// ===========================================================================

#[test]
fn test_phase8b_parity_sigma_bullets_and_zkp() {
    let mut checks = 0usize;

    // 8a. ZKP.prove, ZKP.sim_prove, ZKP.verify (2-arg & 3-arg)
    let stmt = Value::Tuple(vec![Value::Str("discrete-log".into()), Value::Int(12345)]);
    let wit = Value::Bytes(b"secret-witness-42".to_vec());

    let p2 = assert_3way_call("zkp_prove_2arg", "ZKP.prove", &[stmt.clone(), wit.clone()], 1).unwrap();
    let v2 = assert_3way_call("zkp_verify_2arg", "ZKP.verify", &[stmt.clone(), p2.clone()], 1).unwrap();
    assert_eq!(v2, Value::Bool(true));

    // STD-05: ZKP.sim_prove performs witness-free HVZK simulation taking (tag, stmt, pk).
    let pk_bytes = match &p2 {
        Value::Map(m) => m.get("public_key").cloned().unwrap(),
        _ => unreachable!(),
    };
    let p_sim = assert_3way_call(
        "zkp_sim_prove_3arg",
        "ZKP.sim_prove",
        &[Value::Str("custom-tag".into()), stmt.clone(), pk_bytes],
        1,
    )
    .unwrap();
    if let Value::Map(sm) = &p_sim {
        assert_eq!(sm.get("simulated"), Some(&Value::Bool(true)));
        assert_eq!(sm.get("tag"), Some(&Value::Str("custom-tag".into())));
    } else {
        panic!("ZKP.sim_prove must return a ZKProof map");
    }
    // Non-interactive Fiat-Shamir ZKP.verify must reject unprogrammed HVZK simulated proofs.
    let v_sim = assert_3way_call(
        "zkp_verify_3arg_sim_rejected",
        "ZKP.verify",
        &[Value::Str("custom-tag".into()), stmt.clone(), p_sim],
        1,
    )
    .unwrap();
    assert_eq!(v_sim, Value::Bool(false));
    checks += 4;

    // 8b. SigmaBullets.prove / verify (valid + wrong tag + wrong stmt + tampered fields)
    let sb_proof = assert_3way_call(
        "sb_prove",
        "SigmaBullets.prove",
        &[Value::Str("range-tag".into()), stmt.clone(), wit.clone()],
        1,
    )
    .unwrap();
    assert_eq!(
        assert_3way_call(
            "sb_verify_ok",
            "SigmaBullets.verify",
            &[Value::Str("range-tag".into()), stmt.clone(), sb_proof.clone()],
            1,
        )
        .unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        assert_3way_call(
            "sb_verify_wrong_tag",
            "SigmaBullets.verify",
            &[Value::Str("wrong-tag".into()), stmt.clone(), sb_proof.clone()],
            1,
        )
        .unwrap(),
        Value::Bool(false)
    );
    assert_eq!(
        assert_3way_call(
            "sb_verify_wrong_stmt",
            "SigmaBullets.verify",
            &[Value::Str("range-tag".into()), Value::Int(999), sb_proof.clone()],
            1,
        )
        .unwrap(),
        Value::Bool(false)
    );
    let Value::Map(sb_map) = &sb_proof else {
        unreachable!()
    };
    for field in ["public_key", "commit", "challenge", "response", "stmt_hash"] {
        let mut tampered = sb_map.clone();
        tampered.insert(field.into(), flip_first_byte(tampered.get(field).unwrap()));
        assert_eq!(
            assert_3way_call(
                &format!("sb_verify_tamper_{field}"),
                "SigmaBullets.verify",
                &[Value::Str("range-tag".into()), stmt.clone(), Value::Map(tampered)],
                1,
            )
            .unwrap(),
            Value::Bool(false)
        );
        checks += 1;
    }
    checks += 4;

    // 8c. Pedersen commitments (positive, zero, negative, large BigInt)
    let ped_cases: Vec<(Value, Value)> = vec![
        (Value::Int(0), Value::Int(0)),
        (Value::Int(42), Value::Int(1337)),
        (Value::Int(-17), Value::Int(99)),
        (Value::Int(100), Value::Int(-250)),
        (
            Value::BigInt(BigInt::from(1u128 << 120) + BigInt::from(12345)),
            Value::BigInt(BigInt::from(1u128 << 110) + BigInt::from(67890)),
        ),
    ];
    for (i, (v, r)) in ped_cases.into_iter().enumerate() {
        let _ = assert_3way_call(
            &format!("sb_pedersen_{i}"),
            "SigmaBullets.pedersen_commit",
            &[v, r],
            1,
        )
        .unwrap();
        checks += 1;
    }

    // 8d. Bulletproofs IPA (`n = 1, 2, 4, 8, 16`, 1-arg & 2-arg expected_commit, tampering)
    for &n in &[1usize, 2, 4, 8, 16] {
        let a_vec: Vec<Value> = (0..n).map(|i| Value::Int((i as i128) * 3 - 5)).collect();
        let b_vec: Vec<Value> = (0..n).map(|i| Value::Int((i as i128) * 7 + 2)).collect();
        let proof = assert_3way_call(
            &format!("sb_ipa_prove_{n}"),
            "SigmaBullets.prove_ipa",
            &[Value::List(a_vec), Value::List(b_vec)],
            1,
        )
        .unwrap();

        let Value::Map(pm) = &proof else {
            unreachable!()
        };
        let commit = pm.get("commitment").unwrap().clone();

        // 1-arg verify
        assert_eq!(
            assert_3way_call(
                &format!("sb_ipa_verify1_{n}"),
                "SigmaBullets.verify_ipa",
                &[proof.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        // 2-arg verify (matching expected_commit)
        assert_eq!(
            assert_3way_call(
                &format!("sb_ipa_verify2_ok_{n}"),
                "SigmaBullets.verify_ipa",
                &[commit.clone(), proof.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(true)
        );
        // 2-arg verify (wrong expected_commit)
        assert_eq!(
            assert_3way_call(
                &format!("sb_ipa_verify2_wrong_{n}"),
                "SigmaBullets.verify_ipa",
                &[flip_first_byte(&commit), proof.clone()],
                1,
            )
            .unwrap(),
            Value::Bool(false)
        );
        checks += 4;

        // Tamper commitment, a_final, b_final, L[0], R[0]
        if n == 8 {
            let mut bad_c = pm.clone();
            bad_c.insert("commitment".into(), flip_first_byte(&commit));
            assert_eq!(
                assert_3way_call("sb_ipa_tamper_commit", "SigmaBullets.verify_ipa", &[Value::Map(bad_c)], 1).unwrap(),
                Value::Bool(false)
            );

            let mut bad_af = pm.clone();
            let af = bad_af.get("a_final").unwrap().clone();
            let af_bump = match af {
                Value::BigInt(bi) => Value::BigInt(bi + BigInt::from(1)),
                Value::Int(x) => Value::Int(x + 1),
                other => panic!("unexpected a_final: {other:?}"),
            };
            bad_af.insert("a_final".into(), af_bump);
            assert_eq!(
                assert_3way_call("sb_ipa_tamper_afinal", "SigmaBullets.verify_ipa", &[Value::Map(bad_af)], 1).unwrap(),
                Value::Bool(false)
            );

            for side in ["L", "R"] {
                let mut bad_lr = pm.clone();
                let Value::List(mut items) = bad_lr.get(side).unwrap().clone() else {
                    unreachable!()
                };
                items[0] = flip_first_byte(&items[0]);
                bad_lr.insert(side.into(), Value::List(items));
                assert_eq!(
                    assert_3way_call(&format!("sb_ipa_tamper_{side}"), "SigmaBullets.verify_ipa", &[Value::Map(bad_lr)], 1).unwrap(),
                    Value::Bool(false)
                );
                checks += 1;
            }
            checks += 2;
        }
    }
    println!("SigmaBullets & ZKP 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 9. merkle_root 3-Way Parity (`0..=600` leaves, mixed types, `device="gpu"`)
// ===========================================================================

#[test]
fn test_phase8b_parity_merkle_root() {
    let mut checks = 0usize;
    let mut rng = Rng64::new(0x4E34_61E0);

    for &count in &[0usize, 1, 2, 3, 4, 7, 16, 65, 513, 600] {
        let leaves: Vec<Value> = (0..count)
            .map(|i| match i % 5 {
                0 => Value::Bytes(rng.bytes(16)),
                1 => Value::Str(format!("leaf-{i}-🌳")),
                2 => Value::Int(i as i128 * 17),
                3 => Value::Tuple(vec![Value::Int(i as i128), Value::Bool(i % 2 == 0)]),
                _ => Value::BigInt(BigInt::from(1u128 << 80) + BigInt::from(i)),
            })
            .collect();
        let root = assert_3way_call(
            &format!("merkle_root_{count}"),
            "merkle_root",
            &[Value::List(leaves)],
            1,
        )
        .unwrap();
        assert_eq!(root.as_bytes().unwrap().len(), 32);
        checks += 1;
    }

    // Also test Tuple input (not just List)
    let tup_leaves = Value::Tuple(vec![
        Value::Str("a".into()),
        Value::Bytes(vec![1, 2, 3]),
        Value::Int(99),
    ]);
    let _ = assert_3way_call("merkle_root_tuple", "merkle_root", &[tup_leaves], 1).unwrap();
    checks += 1;

    // `device="gpu"` warning & log parity between SelfHosted and RustReference!
    let sample_leaves = vec![Value::List(vec![
        Value::Str("l0".into()),
        Value::Str("l1".into()),
        Value::Str("l2".into()),
    ])];
    let named = vec![("device".to_string(), Value::Str("gpu".into()))];

    let (sh_val, sh_warns, sh_logs) = with_mode(SelfHostedMode::SelfHosted, || {
        let mut s = EvalSession::new(EvalOptions::default()).with_vm(true);
        let v = call_builtin("merkle_root", &sample_leaves, &named, &mut s).unwrap();
        (v, s.warnings, s.logs)
    });
    let (ref_val, ref_warns, ref_logs) = with_mode(SelfHostedMode::RustReference, || {
        let mut s = EvalSession::new(EvalOptions::default()).with_vm(true);
        let v = call_builtin("merkle_root", &sample_leaves, &named, &mut s).unwrap();
        (v, s.warnings, s.logs)
    });
    assert!(values_equal(&sh_val, &ref_val));
    assert_eq!(sh_warns, ref_warns, "merkle_root device=gpu warnings diverged");
    assert_eq!(sh_logs, ref_logs, "merkle_root device=gpu logs diverged");
    checks += 1;

    println!("merkle_root 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 10. goldreich_levin_bit 3-Way Parity (Bytes, List, Tuple, Int, BigInt)
// ===========================================================================

#[test]
fn test_phase8b_parity_goldreich_levin_bit() {
    let mut checks = 0usize;
    let mut rng = Rng64::new(0x6100_0001);

    // Bytes x Bytes (empty, 1B, 32B, randomized)
    for &len in &[0usize, 1, 2, 16, 32, 64] {
        for rep in 0..4 {
            let x = Value::Bytes(rng.bytes(len));
            let r = Value::Bytes(rng.bytes(len));
            let bit = assert_3way_call(
                &format!("gl_bytes_{len}_{rep}"),
                "goldreich_levin_bit",
                &[x, r],
                1,
            )
            .unwrap();
            assert!(matches!(bit, Value::Int(0) | Value::Int(1)));
            checks += 1;
        }
    }

    // List x List, Tuple x Tuple, and mixed List/Tuple
    for &len in &[0usize, 1, 7, 32] {
        let x_bits: Vec<Value> = (0..len).map(|_| Value::Int((rng.next_u64() & 1) as i128)).collect();
        let r_bits: Vec<Value> = (0..len).map(|_| Value::Int((rng.next_u64() & 1) as i128)).collect();
        let b_ll = assert_3way_call(
            &format!("gl_list_{len}"),
            "goldreich_levin_bit",
            &[Value::List(x_bits.clone()), Value::List(r_bits.clone())],
            1,
        )
        .unwrap();
        let b_tt = assert_3way_call(
            &format!("gl_tuple_{len}"),
            "goldreich_levin_bit",
            &[Value::Tuple(x_bits.clone()), Value::Tuple(r_bits.clone())],
            1,
        )
        .unwrap();
        let b_lt = assert_3way_call(
            &format!("gl_mixed_{len}"),
            "goldreich_levin_bit",
            &[Value::List(x_bits), Value::Tuple(r_bits)],
            1,
        )
        .unwrap();
        assert_eq!(b_ll, b_tt);
        assert_eq!(b_ll, b_lt);
        checks += 3;
    }

    // Int x Int (0, pos, neg, large)
    for (i, &(a, b)) in [
        (0i128, 0i128),
        (0, 12345),
        (0b101101, 0b110101),
        (-42, 99),
        (-1, -1),
        (i128::MAX / 3, i128::MAX / 7),
    ]
    .iter()
    .enumerate()
    {
        let _ = assert_3way_call(
            &format!("gl_int_{i}"),
            "goldreich_levin_bit",
            &[Value::Int(a), Value::Int(b)],
            1,
        )
        .unwrap();
        checks += 1;
    }

    // BigInt x BigInt (256-bit & 512-bit, different byte lengths)
    let bi_a = BigInt::from_bytes_le(num_bigint::Sign::Plus, &rng.bytes(32));
    let bi_b = BigInt::from_bytes_le(num_bigint::Sign::Plus, &rng.bytes(64));
    let bi_c = BigInt::from_bytes_le(num_bigint::Sign::Minus, &rng.bytes(40));
    for (i, (x, r)) in [
        (bi_a.clone(), bi_b.clone()),
        (bi_b.clone(), bi_a.clone()),
        (bi_c, bi_b),
    ]
    .into_iter()
    .enumerate()
    {
        let _ = assert_3way_call(
            &format!("gl_bigint_{i}"),
            "goldreich_levin_bit",
            &[Value::BigInt(x), Value::BigInt(r)],
            1,
        )
        .unwrap();
        checks += 1;
    }

    println!("goldreich_levin_bit 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 11. All 7 `std.classical.*` 3-Way Parity
// ===========================================================================

#[test]
fn test_phase8b_parity_classical_all_7() {
    let mut checks = 0usize;

    // 11a. Caesar (Str mixed case/punctuation/UTF-8 + List with negative shifts)
    let sample_str = Value::Str("Hello, World! 123 — café & π ZzAa".into());
    let sample_z26 = Value::List(vec![Value::Int(0), Value::Int(7), Value::Int(14), Value::Int(25), Value::Int(-3)]);
    for shift in [-55i128, -3, 0, 3, 13, 25, 29] {
        let ct_s = assert_3way_call(
            &format!("caesar_enc_str_{shift}"),
            "std.classical.Caesar.encrypt",
            &[sample_str.clone(), Value::Int(shift)],
            1,
        )
        .unwrap();
        let pt_s = assert_3way_call(
            &format!("caesar_dec_str_{shift}"),
            "std.classical.Caesar.decrypt",
            &[ct_s, Value::Int(shift)],
            1,
        )
        .unwrap();
        assert_eq!(pt_s, sample_str);

        let ct_l = assert_3way_call(
            &format!("caesar_enc_list_{shift}"),
            "std.classical.Caesar.encrypt",
            &[sample_z26.clone(), Value::Int(shift)],
            1,
        )
        .unwrap();
        let _ = assert_3way_call(
            &format!("caesar_dec_list_{shift}"),
            "std.classical.Caesar.decrypt",
            &[ct_l, Value::Int(shift)],
            1,
        )
        .unwrap();
        checks += 4;
    }

    // 11b. Vigenere (Str/List input x Str/List key)
    let vig_keys = [
        Value::Str("LeMoN!123".into()),
        Value::List(vec![Value::Int(11), Value::Int(4), Value::Int(-14), Value::Int(13)]),
    ];
    for (ki, key) in vig_keys.iter().enumerate() {
        for (ii, inp) in [sample_str.clone(), sample_z26.clone()].iter().enumerate() {
            let ct = assert_3way_call(
                &format!("vig_enc_{ki}_{ii}"),
                "std.classical.Vigenere.encrypt",
                &[inp.clone(), key.clone()],
                1,
            )
            .unwrap();
            let pt = assert_3way_call(
                &format!("vig_dec_{ki}_{ii}"),
                "std.classical.Vigenere.decrypt",
                &[ct, key.clone()],
                1,
            )
            .unwrap();
            if ii == 0 {
                assert_eq!(pt, *inp);
            }
            checks += 2;
        }
    }

    // 11c. Affine (ALL 12 valid coprime `a` mod 26, Str + List)
    let coprime_as = [1i128, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25];
    for (idx, &a) in coprime_as.iter().enumerate() {
        let b = (idx as i128) * 5 - 10;
        let ct_s = assert_3way_call(
            &format!("affine_enc_str_{a}"),
            "std.classical.Affine.encrypt",
            &[sample_str.clone(), Value::Int(a), Value::Int(b)],
            1,
        )
        .unwrap();
        let pt_s = assert_3way_call(
            &format!("affine_dec_str_{a}"),
            "std.classical.Affine.decrypt",
            &[ct_s, Value::Int(a), Value::Int(b)],
            1,
        )
        .unwrap();
        assert_eq!(pt_s, sample_str);

        let ct_l = assert_3way_call(
            &format!("affine_enc_list_{a}"),
            "std.classical.Affine.encrypt",
            &[sample_z26.clone(), Value::Int(a), Value::Int(b)],
            1,
        )
        .unwrap();
        let _ = assert_3way_call(
            &format!("affine_dec_list_{a}"),
            "std.classical.Affine.decrypt",
            &[ct_l, Value::Int(a), Value::Int(b)],
            1,
        )
        .unwrap();
        checks += 4;
    }

    // 11d. Substitution (26-char Str + 26-int List perm, Str + List input)
    let perm_str = Value::Str("QWERTYUIOPASDFGHJKLZXCVBNM".into());
    let perm_list = Value::List((0..26i128).rev().collect::<Vec<_>>().into_iter().map(Value::Int).collect());
    for (pi, perm) in [perm_str, perm_list].iter().enumerate() {
        for (ii, inp) in [sample_str.clone(), sample_z26.clone()].iter().enumerate() {
            let ct = assert_3way_call(
                &format!("sub_enc_{pi}_{ii}"),
                "std.classical.Substitution.encrypt",
                &[inp.clone(), perm.clone()],
                1,
            )
            .unwrap();
            let pt = assert_3way_call(
                &format!("sub_dec_{pi}_{ii}"),
                "std.classical.Substitution.decrypt",
                &[ct, perm.clone()],
                1,
            )
            .unwrap();
            if ii == 0 {
                assert_eq!(pt, *inp);
            }
            checks += 2;
        }
    }

    // 11e. Hill (`Value::Matrix`, `[[a,b],[c,d]]`, `[a,b,c,d]`, odd-length `'X'` padding + even-length Str/List)
    // Key matrix [[3, 3], [2, 5]] has det = 15 - 6 = 9, gcd(9, 26) = 1
    let hill_mat = Value::Matrix {
        field: None,
        rows: 2,
        cols: 2,
        data: vec![Value::Int(3), Value::Int(3), Value::Int(2), Value::Int(5)],
    };
    let hill_nested = Value::List(vec![
        Value::List(vec![Value::Int(3), Value::Int(3)]),
        Value::List(vec![Value::Int(2), Value::Int(5)]),
    ]);
    let hill_flat = Value::List(vec![Value::Int(3), Value::Int(3), Value::Int(2), Value::Int(5)]);

    let hill_inputs = [
        ("even_str", Value::Str("HELP".into()), true),
        ("odd_str", Value::Str("Hi, Bob!".into()), false), // 5 letters -> pads with 'X'
        ("even_list", Value::List(vec![Value::Int(7), Value::Int(4), Value::Int(11), Value::Int(15)]), true),
        ("odd_list", Value::List(vec![Value::Int(0), Value::Int(1), Value::Int(2)]), false),
    ];
    for (ki, key) in [hill_mat, hill_nested, hill_flat].iter().enumerate() {
        for (lbl, inp, exact_rt) in &hill_inputs {
            let ct = assert_3way_call(
                &format!("hill_enc_{ki}_{lbl}"),
                "std.classical.Hill.encrypt",
                &[inp.clone(), key.clone()],
                1,
            )
            .unwrap();
            let pt = assert_3way_call(
                &format!("hill_dec_{ki}_{lbl}"),
                "std.classical.Hill.decrypt",
                &[ct, key.clone()],
                1,
            )
            .unwrap();
            if *exact_rt {
                assert_eq!(pt, *inp);
            }
            checks += 2;
        }
    }

    // 11f. OTP (empty, equal-len, longer-key Bytes)
    let otp_cases = [
        (vec![], vec![]),
        (vec![], vec![0xaa, 0xbb]),
        (b"exact-length-pad".to_vec(), (0..16u8).collect()),
        (b"short".to_vec(), vec![0x5a; 32]),
    ];
    for (i, (pt_b, k_b)) in otp_cases.into_iter().enumerate() {
        let pt_v = Value::Bytes(pt_b);
        let k_v = Value::Bytes(k_b);
        let ct = assert_3way_call(
            &format!("otp_enc_{i}"),
            "std.classical.OTP.encrypt",
            &[pt_v.clone(), k_v.clone()],
            1,
        )
        .unwrap();
        let dec = assert_3way_call(
            &format!("otp_dec_{i}"),
            "std.classical.OTP.decrypt",
            &[ct, k_v],
            1,
        )
        .unwrap();
        assert_eq!(dec, pt_v);
        checks += 2;
    }

    // 11g. RailFence (`rails=1, 2, 3, 5, 10` on ASCII Str, Unicode Str, and Bytes)
    let rf_inputs = [
        Value::Str("WEAREDISCOVEREDFLEEATONCE".into()),
        Value::Str("αβγδεζηθικλμνξοπρστυφχψω🔒".into()),
        Value::Bytes((0..29u8).collect()),
    ];
    for (ii, inp) in rf_inputs.iter().enumerate() {
        for &rails in &[1i128, 2, 3, 5, 10] {
            let ct = assert_3way_call(
                &format!("rf_enc_{ii}_r{rails}"),
                "std.classical.RailFence.encrypt",
                &[inp.clone(), Value::Int(rails)],
                1,
            )
            .unwrap();
            let pt = assert_3way_call(
                &format!("rf_dec_{ii}_r{rails}"),
                "std.classical.RailFence.decrypt",
                &[ct, Value::Int(rails)],
                1,
            )
            .unwrap();
            assert_eq!(pt, *inp);
            checks += 2;
        }
    }
    println!("All 7 std.classical.* 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 12. All 6 `std.legacy.*` 3-Way Parity
// ===========================================================================

#[test]
fn test_phase8b_parity_legacy_all_6() {
    let mut checks = 0usize;
    let mut rng = Rng64::new(0x1E6A_C700);

    // 12a. DoubleDES
    for i in 0..5 {
        let blk = Value::Bytes(rng.bytes(8));
        let k1 = Value::Bytes(rng.bytes(8));
        let k2 = Value::Bytes(rng.bytes(8));
        let ct = assert_3way_call(
            &format!("ddes_enc_{i}"),
            "std.legacy.DoubleDES.encrypt",
            &[blk.clone(), k1.clone(), k2.clone()],
            1,
        )
        .unwrap();
        let pt = assert_3way_call(
            &format!("ddes_dec_{i}"),
            "std.legacy.DoubleDES.decrypt",
            &[ct, k1, k2],
            1,
        )
        .unwrap();
        assert_eq!(pt, blk);
        checks += 2;
    }

    // 12b. TripleDES (16-byte 2-key AND 24-byte 3-key)
    for &klen in &[16usize, 24] {
        for i in 0..4 {
            let blk = Value::Bytes(rng.bytes(8));
            let key = Value::Bytes(rng.bytes(klen));
            let ct = assert_3way_call(
                &format!("3des_enc_{klen}_{i}"),
                "std.legacy.TripleDES.encrypt",
                &[blk.clone(), key.clone()],
                1,
            )
            .unwrap();
            let pt = assert_3way_call(
                &format!("3des_dec_{klen}_{i}"),
                "std.legacy.TripleDES.decrypt",
                &[ct, key],
                1,
            )
            .unwrap();
            assert_eq!(pt, blk);
            checks += 2;
        }
    }
    // Verify 2-key (K1||K2) equals 3-key (K1||K2||K1)
    let blk8 = Value::Bytes(rng.bytes(8));
    let k1_8 = rng.bytes(8);
    let k2_8 = rng.bytes(8);
    let mut k16 = Vec::new();
    k16.extend_from_slice(&k1_8);
    k16.extend_from_slice(&k2_8);
    let mut k24 = k16.clone();
    k24.extend_from_slice(&k1_8);
    let ct16 = assert_3way_call("3des_equiv_16", "std.legacy.TripleDES.encrypt", &[blk8.clone(), Value::Bytes(k16)], 1).unwrap();
    let ct24 = assert_3way_call("3des_equiv_24", "std.legacy.TripleDES.encrypt", &[blk8, Value::Bytes(k24)], 1).unwrap();
    assert_eq!(ct16, ct24);
    checks += 2;

    // 12c. AES_ECB (0, 16, 32, 48 bytes)
    let aes_key = Value::Bytes(rng.bytes(16));
    for &len in &[0usize, 16, 32, 48] {
        let pt = Value::Bytes(rng.bytes(len));
        let ct = assert_3way_call(
            &format!("ecb_enc_{len}"),
            "std.legacy.AES_ECB.encrypt",
            &[pt.clone(), aes_key.clone()],
            1,
        )
        .unwrap();
        let dec = assert_3way_call(
            &format!("ecb_dec_{len}"),
            "std.legacy.AES_ECB.decrypt",
            &[ct, aes_key.clone()],
            1,
        )
        .unwrap();
        assert_eq!(dec, pt);
        checks += 2;
    }

    // 12d. AES_CBC_NoMAC (0, 1, 15, 16, 17, 31, 32 bytes PKCS#7)
    let iv = Value::Bytes(rng.bytes(16));
    for &len in &[0usize, 1, 15, 16, 17, 31, 32] {
        let pt = Value::Bytes(rng.bytes(len));
        let ct = assert_3way_call(
            &format!("cbc_enc_{len}"),
            "std.legacy.AES_CBC_NoMAC.encrypt",
            &[pt.clone(), aes_key.clone(), iv.clone()],
            1,
        )
        .unwrap();
        assert_eq!(ct.as_bytes().unwrap().len(), (len / 16 + 1) * 16);
        let dec = assert_3way_call(
            &format!("cbc_dec_{len}"),
            "std.legacy.AES_CBC_NoMAC.decrypt",
            &[ct, aes_key.clone(), iv.clone()],
            1,
        )
        .unwrap();
        assert_eq!(dec, pt);
        checks += 2;
    }

    // 12e. CBC_MAC (16, 32, 48 bytes + classic variable-length length-extension forgery)
    for &len in &[16usize, 32, 48] {
        let m = Value::Bytes(rng.bytes(len));
        let tag = assert_3way_call(
            &format!("cbcmac_{len}"),
            "std.legacy.CBC_MAC.mac",
            &[aes_key.clone(), m],
            1,
        )
        .unwrap();
        assert_eq!(tag.as_bytes().unwrap().len(), 16);
        checks += 1;
    }
    // Variable-length CBC-MAC forgery: MAC(K, M1 || (M2 XOR T1)) == MAC(K, M2)
    let m1 = rng.bytes(16);
    let m2 = rng.bytes(16);
    let t1 = assert_3way_call("cbcmac_forge_t1", "std.legacy.CBC_MAC.mac", &[aes_key.clone(), Value::Bytes(m1.clone())], 1).unwrap().as_bytes().unwrap();
    let t2 = assert_3way_call("cbcmac_forge_t2", "std.legacy.CBC_MAC.mac", &[aes_key.clone(), Value::Bytes(m2.clone())], 1).unwrap().as_bytes().unwrap();
    let mut forged = m1.clone();
    for i in 0..16 {
        forged.push(m2[i] ^ t1[i]);
    }
    let t_forged = assert_3way_call("cbcmac_forge_check", "std.legacy.CBC_MAC.mac", &[aes_key.clone(), Value::Bytes(forged)], 1).unwrap().as_bytes().unwrap();
    assert_eq!(t_forged, t2, "variable-length CBC-MAC forgery must hold");
    checks += 3;

    // 12f. TextbookRSA (positive & negative invertible exponents, large moduli)
    // p = 61, q = 53 => n = 3233, phi = 3120, e = 17, d = 2753
    let ct_small = assert_3way_call(
        "trsa_enc_small",
        "std.legacy.TextbookRSA.encrypt",
        &[Value::Int(65), Value::Int(17), Value::Int(3233)],
        1,
    )
    .unwrap();
    assert_eq!(ct_small, Value::Int(2790));
    let pt_small = assert_3way_call(
        "trsa_dec_small",
        "std.legacy.TextbookRSA.decrypt",
        &[ct_small, Value::Int(2753), Value::Int(3233)],
        1,
    )
    .unwrap();
    assert_eq!(pt_small, Value::Int(65));

    // Negative invertible exponent: 7^(-3) mod 3233
    let neg_pow = assert_3way_call(
        "trsa_neg_exp",
        "std.legacy.TextbookRSA.encrypt",
        &[Value::Int(7), Value::Int(-3), Value::Int(3233)],
        1,
    )
    .unwrap();
    let check_one = assert_3way_call(
        "trsa_neg_exp_inv",
        "std.legacy.TextbookRSA.encrypt",
        &[neg_pow, Value::Int(-1), Value::Int(3233)],
        1,
    )
    .unwrap();
    assert_eq!(check_one, Value::Int(343)); // 7^3 = 343

    // Large BigInt modulus (p, q ~ 2^128)
    let p_big = BigInt::parse_bytes(b"340282366920938463463374607431768211507", 10).unwrap();
    let q_big = BigInt::parse_bytes(b"340282366920938463463374607431768211537", 10).unwrap();
    let n_big = &p_big * &q_big;
    let m_big = BigInt::parse_bytes(b"1234567890123456789012345678901234567890", 10).unwrap();
    let _ = assert_3way_call(
        "trsa_large_mod",
        "std.legacy.TextbookRSA.encrypt",
        &[Value::BigInt(m_big), Value::Int(65537), Value::BigInt(n_big)],
        1,
    )
    .unwrap();
    checks += 5;

    println!("All 6 std.legacy.* 3-way parity checks passed: {checks}");
}

// ===========================================================================
// 13. Exhaustive Error-Semantics Parity Across All 22 Primitives
// ===========================================================================

#[test]
fn test_phase8b_error_semantics_parity_all_22() {
    let mut err_checks = 0usize;
    let mut check_err = |label: &str, builtin: &str, args: &[Value]| {
        assert_3way_err(label, builtin, args);
        err_checks += 1;
    };

    // --- FROST ---
    check_err("frost_kg_0args", "FROST.keygen", &[]);
    check_err("frost_kg_t0", "FROST.keygen", &[Value::Int(0), Value::Int(3)]);
    check_err("frost_kg_t_gt_n", "FROST.keygen", &[Value::Int(4), Value::Int(3)]);
    check_err("frost_kg_n65", "FROST.keygen", &[Value::Int(2), Value::Int(65)]);
    check_err("frost_nc_bad_arg", "FROST.nonce_commit", &[Value::Int(1)]);
    check_err("frost_sign_0args", "FROST.sign_share", &[]);
    check_err("frost_agg_empty_comms", "FROST.aggregate", &[Value::List(vec![]), Value::List(vec![]), Value::Bytes(vec![])]);
    check_err("frost_verify_2args", "FROST.verify", &[Value::Int(1), Value::Int(2)]);

    // Valid FROST keygen for duplicate id / missing signer / id mismatch tests
    let Value::Tuple(fkg) = assert_3way_call("err_prep_frost", "FROST.keygen", &[Value::Int(2), Value::Int(3)], 999).unwrap() else { unreachable!() };
    let Value::List(fshares) = fkg[1].clone() else { unreachable!() };
    let Value::Tuple(nc0) = assert_3way_call("err_prep_nc0", "FROST.nonce_commit", &[fshares[0].clone()], 998).unwrap() else { unreachable!() };
    let Value::Tuple(nc1) = assert_3way_call("err_prep_nc1", "FROST.nonce_commit", &[fshares[1].clone()], 997).unwrap() else { unreachable!() };
    // share/nonce id mismatch
    check_err("frost_sign_id_mismatch", "FROST.sign_share", &[fshares[0].clone(), nc1[0].clone(), Value::List(vec![nc0[1].clone(), nc1[1].clone()]), Value::Str("m".into())]);
    // duplicate signer id in all_comms
    check_err("frost_sign_dup_id", "FROST.sign_share", &[fshares[0].clone(), nc0[0].clone(), Value::List(vec![nc0[1].clone(), nc0[1].clone()]), Value::Str("m".into())]);
    // signer missing from all_comms
    check_err("frost_sign_missing_signer", "FROST.sign_share", &[fshares[2].clone(), nc0[0].clone(), Value::List(vec![nc0[1].clone(), nc1[1].clone()]), Value::Str("m".into())]);

    // --- IPFE ---
    check_err("ipfe_setup_0args", "IPFE.setup", &[]);
    check_err("ipfe_setup_dim0", "IPFE.setup", &[Value::Int(0)]);
    check_err("ipfe_setup_dim129", "IPFE.setup", &[Value::Int(129)]);
    let Value::Tuple(ipfe_kp) = assert_3way_call("err_prep_ipfe", "IPFE.setup", &[Value::Int(2)], 996).unwrap() else { unreachable!() };
    check_err("ipfe_kg_dim_mismatch", "IPFE.keygen", &[ipfe_kp[1].clone(), Value::List(vec![Value::Int(1)])]);
    check_err("ipfe_enc_dim_mismatch", "IPFE.encrypt", &[ipfe_kp[0].clone(), Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3)])]);
    // Discrete log out of [-100000, 100000]
    let big_sk = assert_3way_call("err_prep_ipfe_sk", "IPFE.keygen", &[ipfe_kp[1].clone(), Value::List(vec![Value::Int(1000), Value::Int(0)])], 1).unwrap();
    let big_ct = assert_3way_call("err_prep_ipfe_ct", "IPFE.encrypt", &[ipfe_kp[0].clone(), Value::List(vec![Value::Int(200), Value::Int(0)])], 995).unwrap();
    check_err("ipfe_dec_dlog_oob", "IPFE.decrypt", &[big_sk, big_ct]);

    // --- ABE ---
    check_err("abe_setup_1arg", "ABE.setup", &[Value::Int(1)]);
    check_err("abe_kg_1arg", "ABE.keygen", &[Value::Int(1)]);
    let Value::Tuple(abe_kp) = assert_3way_call("err_prep_abe", "ABE.setup", &[], 994).unwrap() else { unreachable!() };
    check_err("abe_enc_thr0", "ABE.encrypt", &[abe_kp[0].clone(), Value::List(vec![Value::Str("a".into())]), Value::Int(0), Value::Str("m".into())]);
    check_err("abe_enc_thr_gt_m", "ABE.encrypt", &[abe_kp[0].clone(), Value::List(vec![Value::Str("a".into())]), Value::Int(2), Value::Str("m".into())]);
    check_err("abe_dec_bad_sk", "ABE.decrypt", &[Value::Int(1), Value::Int(2)]);

    // --- PuncturedPRF ---
    check_err("pprf_kg_1arg", "PuncturedPRF.keygen", &[Value::Int(1)]);
    check_err("pprf_eval_short_key", "PuncturedPRF.eval", &[Value::Bytes(vec![0; 16]), Value::Int(1)]);
    check_err("pprf_punct_short_key", "PuncturedPRF.puncture", &[Value::Bytes(vec![0; 31]), Value::Int(1)]);
    check_err("pprf_eval_punct_not_map", "PuncturedPRF.eval_punctured", &[Value::Bytes(vec![0; 32]), Value::Int(1)]);

    // --- iO ---
    check_err("io_obf_1arg", "iO.obfuscate", &[Value::Str("t".into())]);
    check_err("io_obf_bad_spec", "iO.obfuscate", &[Value::Str("t".into()), Value::Int(42)]);
    check_err("io_eval_bad_circ", "iO.eval", &[Value::Int(42), Value::Int(0)]);
    check_err("io_eq_neg_dom", "iO.check_equiv", &[Value::List(vec![]), Value::List(vec![]), Value::Int(-1)]);
    check_err("io_eq_str_dom", "iO.check_equiv", &[Value::List(vec![]), Value::List(vec![]), Value::Str("bad".into())]);
    check_err("io_sw_kg_1arg", "iO.sw_pke_keygen", &[Value::Int(1)]);
    check_err("io_sw_enc_bad_pk", "iO.sw_pke_encrypt", &[Value::Int(1), Value::Str("m".into())]);
    check_err("io_sw_dec_bad_sk", "iO.sw_pke_decrypt", &[Value::Int(1), Value::Int(2)]);

    // --- PathORAM ---
    check_err("oram_init_nb0", "PathORAM.init", &[Value::Int(0), Value::Int(4)]);
    check_err("oram_init_nb5000", "PathORAM.init", &[Value::Int(5000), Value::Int(4)]);
    check_err("oram_init_bz0", "PathORAM.init", &[Value::Int(8), Value::Int(0)]);
    check_err("oram_init_bz65", "PathORAM.init", &[Value::Int(8), Value::Int(65)]);
    let oram_st = assert_3way_call("err_prep_oram", "PathORAM.init", &[Value::Int(4), Value::Int(2)], 993).unwrap();
    check_err("oram_acc_2args", "PathORAM.access", &[oram_st.clone(), Value::Str("read".into())]);
    check_err("oram_acc_bad_op", "PathORAM.access", &[oram_st.clone(), Value::Str("delete".into()), Value::Int(0)]);
    check_err("oram_acc_addr_neg", "PathORAM.access", &[oram_st.clone(), Value::Str("read".into()), Value::Int(-1)]);
    check_err("oram_acc_addr_oob", "PathORAM.access", &[oram_st, Value::Str("read".into()), Value::Int(4)]);

    // --- SigmaBullets / ZKP / merkle_root / goldreich_levin_bit ---
    check_err("sb_ped_1arg", "SigmaBullets.pedersen_commit", &[Value::Int(1)]);
    check_err("sb_ipa_empty", "SigmaBullets.prove_ipa", &[Value::List(vec![]), Value::List(vec![])]);
    check_err("sb_ipa_nonpow2_3", "SigmaBullets.prove_ipa", &[Value::List(vec![Value::Int(1); 3]), Value::List(vec![Value::Int(1); 3])]);
    check_err("sb_ipa_nonpow2_6", "SigmaBullets.prove_ipa", &[Value::List(vec![Value::Int(1); 6]), Value::List(vec![Value::Int(1); 6])]);
    check_err("sb_ipa_mismatch_len", "SigmaBullets.prove_ipa", &[Value::List(vec![Value::Int(1); 2]), Value::List(vec![Value::Int(1); 4])]);
    check_err("sb_ipa_not_list", "SigmaBullets.prove_ipa", &[Value::Int(1), Value::Int(2)]);
    check_err("sb_verify_ipa_0args", "SigmaBullets.verify_ipa", &[]);
    check_err("merkle_0args", "merkle_root", &[]);
    check_err("merkle_non_list", "merkle_root", &[Value::Str("not-a-list".into())]);
    check_err("gl_1arg", "goldreich_levin_bit", &[Value::Int(1)]);
    check_err("gl_bytes_mismatch", "goldreich_levin_bit", &[Value::Bytes(vec![1, 2]), Value::Bytes(vec![1])]);
    check_err("gl_list_mismatch", "goldreich_levin_bit", &[Value::List(vec![Value::Int(1)]), Value::List(vec![Value::Int(1), Value::Int(0)])]);
    check_err("gl_list_nonscalar", "goldreich_levin_bit", &[Value::List(vec![Value::Str("x".into())]), Value::List(vec![Value::Int(1)])]);

    // --- std.classical.* ---
    check_err("caesar_1arg", "std.classical.Caesar.encrypt", &[Value::Str("A".into())]);
    check_err("caesar_bad_type", "std.classical.Caesar.encrypt", &[Value::Bytes(vec![1]), Value::Int(3)]);
    check_err("vig_empty_str_key", "std.classical.Vigenere.encrypt", &[Value::Str("ABC".into()), Value::Str("123!".into())]);
    check_err("vig_empty_list_key", "std.classical.Vigenere.encrypt", &[Value::Str("ABC".into()), Value::List(vec![])]);
    for &bad_a in &[0i128, 2, 4, 13, 26] {
        check_err(&format!("affine_noncoprime_{bad_a}"), "std.classical.Affine.encrypt", &[Value::Str("ABC".into()), Value::Int(bad_a), Value::Int(5)]);
    }
    check_err("sub_short_perm", "std.classical.Substitution.encrypt", &[Value::Str("A".into()), Value::Str("ABCDEF".into())]);
    check_err("sub_dup_letter", "std.classical.Substitution.encrypt", &[Value::Str("A".into()), Value::Str("AABCDEFGHIJKLMNOPQRSTUVWX".into())]);
    check_err("sub_nonletter", "std.classical.Substitution.encrypt", &[Value::Str("A".into()), Value::Str("1BCDEFGHIJKLMNOPQRSTUVWXYZ".into())]);
    check_err("sub_oob_int", "std.classical.Substitution.encrypt", &[Value::Str("A".into()), Value::List((1..=26i128).map(Value::Int).collect())]);
    check_err("hill_singular", "std.classical.Hill.encrypt", &[Value::Str("HELP".into()), Value::List(vec![Value::Int(2), Value::Int(4), Value::Int(1), Value::Int(2)])]);
    check_err("hill_det_even", "std.classical.Hill.encrypt", &[Value::Str("HELP".into()), Value::List(vec![Value::Int(2), Value::Int(0), Value::Int(0), Value::Int(3)])]);
    check_err("hill_odd_dec_str", "std.classical.Hill.decrypt", &[Value::Str("ABC".into()), Value::List(vec![Value::Int(3), Value::Int(3), Value::Int(2), Value::Int(5)])]);
    check_err("hill_odd_dec_list", "std.classical.Hill.decrypt", &[Value::List(vec![Value::Int(0), Value::Int(1), Value::Int(2)]), Value::List(vec![Value::Int(3), Value::Int(3), Value::Int(2), Value::Int(5)])]);
    check_err("otp_short_key", "std.classical.OTP.encrypt", &[Value::Bytes(vec![1, 2, 3, 4]), Value::Bytes(vec![1, 2, 3])]);
    check_err("rf_rails0", "std.classical.RailFence.encrypt", &[Value::Str("HELLO".into()), Value::Int(0)]);
    check_err("rf_rails_neg", "std.classical.RailFence.decrypt", &[Value::Str("HELLO".into()), Value::Int(-2)]);

    // --- std.legacy.* ---
    check_err("ddes_bad_blk", "std.legacy.DoubleDES.encrypt", &[Value::Bytes(vec![0; 7]), Value::Bytes(vec![0; 8]), Value::Bytes(vec![0; 8])]);
    check_err("ddes_bad_k1", "std.legacy.DoubleDES.encrypt", &[Value::Bytes(vec![0; 8]), Value::Bytes(vec![0; 9]), Value::Bytes(vec![0; 8])]);
    check_err("ddes_bad_k2", "std.legacy.DoubleDES.decrypt", &[Value::Bytes(vec![0; 8]), Value::Bytes(vec![0; 8]), Value::Bytes(vec![0; 4])]);
    check_err("3des_bad_key", "std.legacy.TripleDES.encrypt", &[Value::Bytes(vec![0; 8]), Value::Bytes(vec![0; 20])]);
    check_err("3des_bad_blk", "std.legacy.TripleDES.decrypt", &[Value::Bytes(vec![0; 16]), Value::Bytes(vec![0; 24])]);
    check_err("ecb_bad_key", "std.legacy.AES_ECB.encrypt", &[Value::Bytes(vec![0; 16]), Value::Bytes(vec![0; 15])]);
    check_err("ecb_non_mult16", "std.legacy.AES_ECB.encrypt", &[Value::Bytes(vec![0; 17]), Value::Bytes(vec![0; 16])]);
    check_err("cbc_bad_key", "std.legacy.AES_CBC_NoMAC.encrypt", &[Value::Bytes(vec![0; 5]), Value::Bytes(vec![0; 12]), Value::Bytes(vec![0; 16])]);
    check_err("cbc_bad_iv", "std.legacy.AES_CBC_NoMAC.encrypt", &[Value::Bytes(vec![0; 5]), Value::Bytes(vec![0; 16]), Value::Bytes(vec![0; 12])]);
    check_err("cbc_dec_empty", "std.legacy.AES_CBC_NoMAC.decrypt", &[Value::Bytes(vec![]), Value::Bytes(vec![0; 16]), Value::Bytes(vec![0; 16])]);
    check_err("cbc_dec_non_mult16", "std.legacy.AES_CBC_NoMAC.decrypt", &[Value::Bytes(vec![0; 15]), Value::Bytes(vec![0; 16]), Value::Bytes(vec![0; 16])]);
    // Bad PKCS#7 padding: encrypt a block, flip last byte of IV so final decrypted byte changes
    let k16 = Value::Bytes(vec![0x11; 16]);
    let iv16 = Value::Bytes(vec![0x22; 16]);
    let valid_cbc_ct = assert_3way_call("err_prep_cbc", "std.legacy.AES_CBC_NoMAC.encrypt", &[Value::Bytes(b"hello".to_vec()), k16.clone(), iv16.clone()], 1).unwrap();
    let mut bad_iv = vec![0x22u8; 16];
    bad_iv[15] ^= 0x0b; // changes pad byte 11 -> 0 (invalid PKCS#7!)
    check_err("cbc_dec_bad_pad_zero", "std.legacy.AES_CBC_NoMAC.decrypt", &[valid_cbc_ct.clone(), k16.clone(), Value::Bytes(bad_iv)]);
    let mut bad_iv2 = vec![0x22u8; 16];
    bad_iv2[14] ^= 0x01; // corrupts penultimate pad byte
    check_err("cbc_dec_bad_pad_inconsistent", "std.legacy.AES_CBC_NoMAC.decrypt", &[valid_cbc_ct, k16.clone(), Value::Bytes(bad_iv2)]);
    check_err("cbcmac_empty", "std.legacy.CBC_MAC.mac", &[k16.clone(), Value::Bytes(vec![])]);
    check_err("cbcmac_non_mult16", "std.legacy.CBC_MAC.mac", &[k16, Value::Bytes(vec![0; 17])]);
    check_err("cbcmac_bad_key", "std.legacy.CBC_MAC.mac", &[Value::Bytes(vec![0; 8]), Value::Bytes(vec![0; 16])]);
    check_err("trsa_n1", "std.legacy.TextbookRSA.encrypt", &[Value::Int(5), Value::Int(3), Value::Int(1)]);
    check_err("trsa_n0", "std.legacy.TextbookRSA.decrypt", &[Value::Int(5), Value::Int(3), Value::Int(0)]);
    check_err("trsa_neg_noninv", "std.legacy.TextbookRSA.encrypt", &[Value::Int(6), Value::Int(-1), Value::Int(12)]);

    println!("Error-semantics 3-way parity checks passed: {err_checks}");
}

// ===========================================================================
// 14. 8-Thread OS Concurrency Stress Test Across All 4 New Modules
// ===========================================================================

#[test]
fn test_phase8b_8thread_concurrency_stress() {
    let _ = verify_all_modules_vm_compiled().unwrap();

    let mut handles = Vec::with_capacity(8);
    for tid in 0..8usize {
        handles.push(std::thread::spawn(move || {
            let base_seed = 80_000 + (tid as u64) * 1000;
            for iter in 0..3u64 {
                let seed = base_seed + iter * 100;

                // Module 9: frontier_advanced.oven (FROST + IPFE + ABE + PPRF + iO + PathORAM)
                let Value::Tuple(fkg) =
                    assert_3way_call(&format!("t{tid}_i{iter}_frost_kg"), "FROST.keygen", &[Value::Int(2), Value::Int(3)], seed).unwrap()
                else { unreachable!() };
                let Value::List(fsh) = fkg[1].clone() else { unreachable!() };
                let Value::Tuple(nc0) = assert_3way_call(&format!("t{tid}_i{iter}_nc0"), "FROST.nonce_commit", &[fsh[0].clone()], seed + 1).unwrap() else { unreachable!() };
                let Value::Tuple(nc1) = assert_3way_call(&format!("t{tid}_i{iter}_nc1"), "FROST.nonce_commit", &[fsh[1].clone()], seed + 2).unwrap() else { unreachable!() };
                let comms = Value::List(vec![nc1[1].clone(), nc0[1].clone()]);
                let fmsg = Value::Str(format!("thread-{tid}-iter-{iter}"));
                let ps0 = assert_3way_call(&format!("t{tid}_i{iter}_ps0"), "FROST.sign_share", &[fsh[0].clone(), nc0[0].clone(), comms.clone(), fmsg.clone()], seed + 3).unwrap();
                let ps1 = assert_3way_call(&format!("t{tid}_i{iter}_ps1"), "FROST.sign_share", &[fsh[1].clone(), nc1[0].clone(), comms.clone(), fmsg.clone()], seed + 4).unwrap();
                let sig = assert_3way_call(&format!("t{tid}_i{iter}_agg"), "FROST.aggregate", &[comms, Value::List(vec![ps0, ps1]), fmsg.clone()], 1).unwrap();
                assert_eq!(
                    assert_3way_call(&format!("t{tid}_i{iter}_vfy"), "FROST.verify", &[fkg[0].clone(), fmsg, sig], 1).unwrap(),
                    Value::Bool(true)
                );

                let Value::Tuple(ipfe) = assert_3way_call(&format!("t{tid}_i{iter}_ipfe"), "IPFE.setup", &[Value::Int(4)], seed + 10).unwrap() else { unreachable!() };
                let sk_y = assert_3way_call(&format!("t{tid}_i{iter}_ipfe_kg"), "IPFE.keygen", &[ipfe[1].clone(), Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3), Value::Int(4)])], 1).unwrap();
                let ct_x = assert_3way_call(&format!("t{tid}_i{iter}_ipfe_enc"), "IPFE.encrypt", &[ipfe[0].clone(), Value::List(vec![Value::Int(tid as i128), Value::Int(1), Value::Int(-1), Value::Int(2)])], seed + 11).unwrap();
                let dec_ip = assert_3way_call(&format!("t{tid}_i{iter}_ipfe_dec"), "IPFE.decrypt", &[sk_y, ct_x], 1).unwrap();
                assert_eq!(dec_ip, Value::Int(tid as i128 + 2 - 3 + 8));

                let Value::Tuple(abe) = assert_3way_call(&format!("t{tid}_i{iter}_abe"), "ABE.setup", &[], seed + 20).unwrap() else { unreachable!() };
                let attrs = Value::List(vec![Value::Str(format!("t{tid}")), Value::Str("shared".into())]);
                let abe_sk = assert_3way_call(&format!("t{tid}_i{iter}_abe_kg"), "ABE.keygen", &[abe[1].clone(), attrs.clone()], seed + 21).unwrap();
                let abe_msg = Value::Str(format!("abe-{tid}-{iter}"));
                let abe_ct = assert_3way_call(&format!("t{tid}_i{iter}_abe_enc"), "ABE.encrypt", &[abe[0].clone(), attrs, Value::Int(2), abe_msg.clone()], seed + 22).unwrap();
                assert_eq!(assert_3way_call(&format!("t{tid}_i{iter}_abe_dec"), "ABE.decrypt", &[abe_sk, abe_ct], 1).unwrap(), abe_msg);

                let pkey = assert_3way_call(&format!("t{tid}_i{iter}_pprf"), "PuncturedPRF.keygen", &[], seed + 30).unwrap();
                let kp = assert_3way_call(&format!("t{tid}_i{iter}_pprf_p"), "PuncturedPRF.puncture", &[pkey.clone(), Value::Int(tid as i128)], 1).unwrap();
                let ev = assert_3way_call(&format!("t{tid}_i{iter}_pprf_e"), "PuncturedPRF.eval", &[pkey, Value::Int(tid as i128 + 100)], 1).unwrap();
                let evp = assert_3way_call(&format!("t{tid}_i{iter}_pprf_ep"), "PuncturedPRF.eval_punctured", &[kp, Value::Int(tid as i128 + 100)], 1).unwrap();
                assert_eq!(ev, evp);

                let Value::Tuple(sw) = assert_3way_call(&format!("t{tid}_i{iter}_sw"), "iO.sw_pke_keygen", &[], seed + 40).unwrap() else { unreachable!() };
                let sw_ct = assert_3way_call(&format!("t{tid}_i{iter}_sw_enc"), "iO.sw_pke_encrypt", &[sw[0].clone(), Value::Int(tid as i128)], seed + 41).unwrap();
                assert_eq!(assert_3way_call(&format!("t{tid}_i{iter}_sw_dec"), "iO.sw_pke_decrypt", &[sw[1].clone(), sw_ct], 1).unwrap(), Value::Int(tid as i128));

                let st0 = assert_3way_call(&format!("t{tid}_i{iter}_oram0"), "PathORAM.init", &[Value::Int(8), Value::Int(4)], seed + 50).unwrap();
                let Value::Tuple(wres) = assert_3way_call(&format!("t{tid}_i{iter}_oram_w"), "PathORAM.access", &[st0, Value::Str("write".into()), Value::Int((tid % 8) as i128), Value::Int(seed as i128)], seed + 51).unwrap() else { unreachable!() };
                let Value::Tuple(rres) = assert_3way_call(&format!("t{tid}_i{iter}_oram_r"), "PathORAM.access", &[wres[0].clone(), Value::Str("read".into()), Value::Int((tid % 8) as i128)], seed + 52).unwrap() else { unreachable!() };
                assert_eq!(rres[1], Value::Int(seed as i128));

                // Module 10: zk_and_helpers.oven
                let ipa = assert_3way_call(&format!("t{tid}_i{iter}_ipa"), "SigmaBullets.prove_ipa", &[Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3), Value::Int(4)]), Value::List(vec![Value::Int(5), Value::Int(6), Value::Int(7), Value::Int(tid as i128)])], 1).unwrap();
                assert_eq!(assert_3way_call(&format!("t{tid}_i{iter}_ipa_v"), "SigmaBullets.verify_ipa", &[ipa], 1).unwrap(), Value::Bool(true));
                let _ = assert_3way_call(&format!("t{tid}_i{iter}_merkle"), "merkle_root", &[Value::List(vec![Value::Int(tid as i128), Value::Int(iter as i128), Value::Str("leaf".into())])], 1).unwrap();
                let _ = assert_3way_call(&format!("t{tid}_i{iter}_gl"), "goldreich_levin_bit", &[Value::Bytes(vec![tid as u8; 16]), Value::Bytes(vec![(iter + 1) as u8; 16])], 1).unwrap();

                // Module 11: classical.oven
                let rf_ct = assert_3way_call(&format!("t{tid}_i{iter}_rf"), "std.classical.RailFence.encrypt", &[Value::Str(format!("CONCURRENT_THREAD_{tid}_ITER_{iter}")), Value::Int(3)], 1).unwrap();
                let _ = assert_3way_call(&format!("t{tid}_i{iter}_rf_d"), "std.classical.RailFence.decrypt", &[rf_ct, Value::Int(3)], 1).unwrap();

                // Module 12: legacy_modes.oven
                let k16 = Value::Bytes(vec![(tid as u8).wrapping_add(1); 16]);
                let iv16 = Value::Bytes(vec![(iter as u8).wrapping_add(7); 16]);
                let cbc_ct = assert_3way_call(&format!("t{tid}_i{iter}_cbc"), "std.legacy.AES_CBC_NoMAC.encrypt", &[Value::Bytes(format!("msg-{tid}-{iter}").into_bytes()), k16.clone(), iv16.clone()], 1).unwrap();
                let _ = assert_3way_call(&format!("t{tid}_i{iter}_cbc_d"), "std.legacy.AES_CBC_NoMAC.decrypt", &[cbc_ct, k16, iv16], 1).unwrap();
            }
        }));
    }

    for (tid, h) in handles.into_iter().enumerate() {
        h.join()
            .unwrap_or_else(|e| panic!("worker thread {tid} panicked: {e:?}"));
    }
    println!("8-thread concurrency stress test passed across all 4 new modules with zero divergences!");
}

// ===========================================================================
// 15. Release Performance Comparison: Self-Hosted `.oven` VM vs. Rust Reference
// ===========================================================================

fn measure_mode_ms<F: FnMut(&mut EvalSession)>(mode: SelfHostedMode, mut f: F) -> f64 {
    with_mode(mode, || {
        let mut s = EvalSession::new(EvalOptions {
            seed: 0xBEEF_CAFE,
            ..Default::default()
        })
        .with_vm(true);
        let t0 = Instant::now();
        f(&mut s);
        t0.elapsed().as_secs_f64() * 1e3
    })
}

#[test]
fn test_phase8b_performance_comparison() {
    // Warm up lazy OnceLock compilation before timing
    let _ = verify_all_modules_vm_compiled().unwrap();

    let mut rows: Vec<(&str, f64, f64)> = Vec::new();

    // 1. FROST (43, 64) full threshold signing round (Benchmark v2 B7)
    let frost_work = |s: &mut EvalSession| {
        let Value::Tuple(kg) =
            call_builtin("FROST.keygen", &[Value::Int(43), Value::Int(64)], &[], s).unwrap()
        else {
            unreachable!()
        };
        let group_pk = kg[0].clone();
        let Value::List(shares) = kg[1].clone() else {
            unreachable!()
        };
        let mut nonces = Vec::with_capacity(43);
        let mut comms = Vec::with_capacity(43);
        for sh in shares.iter().take(43) {
            let Value::Tuple(nc) =
                call_builtin("FROST.nonce_commit", &[sh.clone()], &[], s).unwrap()
            else {
                unreachable!()
            };
            nonces.push(nc[0].clone());
            comms.push(nc[1].clone());
        }
        let all_comms = Value::List(comms);
        let msg = Value::Bytes(b"bench-b7-frost-43-of-64".to_vec());
        let mut psigs = Vec::with_capacity(43);
        for i in 0..43 {
            let ps = call_builtin(
                "FROST.sign_share",
                &[shares[i].clone(), nonces[i].clone(), all_comms.clone(), msg.clone()],
                &[],
                s,
            )
            .unwrap();
            psigs.push(ps);
        }
        let sig = call_builtin(
            "FROST.aggregate",
            &[all_comms, Value::List(psigs), msg.clone()],
            &[],
            s,
        )
        .unwrap();
        let ok = call_builtin("FROST.verify", &[group_pk, msg, sig], &[], s).unwrap();
        assert_eq!(ok, Value::Bool(true));
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, frost_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, frost_work);
    rows.push(("FROST (43,64) full round [B7]", sh, rf));

    // 2. IPFE dim=64 setup + encrypt + keygen + decrypt (Benchmark v2 B8)
    let x64 = Value::List((0..64i128).map(|i| Value::Int((i % 7) - 3)).collect());
    let y64 = Value::List((0..64i128).map(|i| Value::Int((i % 5) + 1)).collect());
    let ipfe_work = |s: &mut EvalSession| {
        let Value::Tuple(kp) = call_builtin("IPFE.setup", &[Value::Int(64)], &[], s).unwrap()
        else {
            unreachable!()
        };
        let ct = call_builtin("IPFE.encrypt", &[kp[0].clone(), x64.clone()], &[], s).unwrap();
        let sk_y = call_builtin("IPFE.keygen", &[kp[1].clone(), y64.clone()], &[], s).unwrap();
        let _ = call_builtin("IPFE.decrypt", &[sk_y, ct], &[], s).unwrap();
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, ipfe_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, ipfe_work);
    rows.push(("IPFE dim=64 full flow [B8]", sh, rf));

    // 3. ABE 8-attribute threshold-5 setup/keygen/encrypt/decrypt
    let abe_attrs = Value::List((0..8).map(|i| Value::Str(format!("attr-{i}"))).collect());
    let abe_msg = Value::Bytes(b"abe-benchmark-payload-8-of-5".to_vec());
    let abe_work = |s: &mut EvalSession| {
        let Value::Tuple(kp) = call_builtin("ABE.setup", &[], &[], s).unwrap() else {
            unreachable!()
        };
        let sk = call_builtin("ABE.keygen", &[kp[1].clone(), abe_attrs.clone()], &[], s).unwrap();
        let ct = call_builtin(
            "ABE.encrypt",
            &[kp[0].clone(), abe_attrs.clone(), Value::Int(5), abe_msg.clone()],
            &[],
            s,
        )
        .unwrap();
        let dec = call_builtin("ABE.decrypt", &[sk, ct], &[], s).unwrap();
        assert_eq!(dec, abe_msg);
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, abe_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, abe_work);
    rows.push(("ABE 8-attr thr=5 full flow", sh, rf));

    // 4. PuncturedPRF keygen + puncture + 10 evals
    let pprf_work = |s: &mut EvalSession| {
        let k = call_builtin("PuncturedPRF.keygen", &[], &[], s).unwrap();
        let kp = call_builtin("PuncturedPRF.puncture", &[k, Value::Int(999)], &[], s).unwrap();
        for i in 0..10i128 {
            let _ = call_builtin("PuncturedPRF.eval_punctured", &[kp.clone(), Value::Int(i)], &[], s).unwrap();
        }
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, pprf_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, pprf_work);
    rows.push(("PuncturedPRF kg+punct+10eval", sh, rf));

    // 5. iO sw_pke keygen + encrypt + decrypt
    let sw_msg = Value::Bytes(b"sahai-waters-bench-msg".to_vec());
    let io_work = |s: &mut EvalSession| {
        let Value::Tuple(kp) = call_builtin("iO.sw_pke_keygen", &[], &[], s).unwrap() else {
            unreachable!()
        };
        let ct = call_builtin("iO.sw_pke_encrypt", &[kp[0].clone(), sw_msg.clone()], &[], s).unwrap();
        let dec = call_builtin("iO.sw_pke_decrypt", &[kp[1].clone(), ct], &[], s).unwrap();
        assert_eq!(dec, sw_msg);
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, io_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, io_work);
    rows.push(("iO sw_pke kg+enc+dec", sh, rf));

    // 6. PathORAM init(64, 4) + 64 accesses (Benchmark v2 B9)
    let oram_work = |s: &mut EvalSession| {
        let mut st = call_builtin("PathORAM.init", &[Value::Int(64), Value::Int(4)], &[], s).unwrap();
        for i in 0..64i128 {
            let op = if i % 2 == 0 { "write" } else { "read" };
            let args = if i % 2 == 0 {
                vec![st, Value::Str(op.into()), Value::Int(i % 64), Value::Int(i * 10)]
            } else {
                vec![st, Value::Str(op.into()), Value::Int((i - 1) % 64)]
            };
            let Value::Tuple(res) = call_builtin("PathORAM.access", &args, &[], s).unwrap() else {
                unreachable!()
            };
            st = res[0].clone();
        }
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, oram_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, oram_work);
    rows.push(("PathORAM (64,4) + 64 ops [B9]", sh, rf));

    // 7. SigmaBullets IPA n=16 prove + verify
    let a16 = Value::List((1..=16i128).map(Value::Int).collect());
    let b16 = Value::List((1..=16i128).rev().map(Value::Int).collect());
    let ipa_work = |s: &mut EvalSession| {
        let proof = call_builtin("SigmaBullets.prove_ipa", &[a16.clone(), b16.clone()], &[], s).unwrap();
        let ok = call_builtin("SigmaBullets.verify_ipa", &[proof], &[], s).unwrap();
        assert_eq!(ok, Value::Bool(true));
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, ipa_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, ipa_work);
    rows.push(("SigmaBullets IPA n=16 p+v", sh, rf));

    // 8a. merkle_root 64 leaves
    let leaves64 = Value::List((0..64).map(|i| Value::Bytes(vec![i as u8; 32])).collect());
    let m64_work = |s: &mut EvalSession| {
        let _ = call_builtin("merkle_root", &[leaves64.clone()], &[], s).unwrap();
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, m64_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, m64_work);
    rows.push(("merkle_root 64 leaves", sh, rf));

    // 8b. merkle_root 1024 leaves
    let leaves1024 = Value::List((0..1024).map(|i| Value::Bytes(vec![(i & 0xff) as u8; 32])).collect());
    let m1024_work = |s: &mut EvalSession| {
        let _ = call_builtin("merkle_root", &[leaves1024.clone()], &[], s).unwrap();
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, m1024_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, m1024_work);
    rows.push(("merkle_root 1024 leaves", sh, rf));

    // 9. Classical & legacy batch loop (100 ops)
    let k16 = Value::Bytes(vec![0x42; 16]);
    let iv16 = Value::Bytes(vec![0x13; 16]);
    let k24 = Value::Bytes(vec![0x24; 24]);
    let b8 = Value::Bytes(vec![0x55; 8]);
    let pt32 = Value::Bytes(vec![0xaa; 32]);
    let txt = Value::Str("ATTACKATDAWNWITHCRYPTOGRAPHY".into());
    let batch_work = |s: &mut EvalSession| {
        for _ in 0..25 {
            let c1 = call_builtin("std.classical.Vigenere.encrypt", &[txt.clone(), Value::Str("KEY".into())], &[], s).unwrap();
            let _ = call_builtin("std.classical.Vigenere.decrypt", &[c1, Value::Str("KEY".into())], &[], s).unwrap();
            let c2 = call_builtin("std.legacy.TripleDES.encrypt", &[b8.clone(), k24.clone()], &[], s).unwrap();
            let _ = call_builtin("std.legacy.AES_CBC_NoMAC.encrypt", &[pt32.clone(), k16.clone(), iv16.clone()], &[], s).unwrap();
            let _ = c2;
        }
    };
    let sh = measure_mode_ms(SelfHostedMode::SelfHosted, batch_work);
    let rf = measure_mode_ms(SelfHostedMode::RustReference, batch_work);
    rows.push(("Classical+Legacy batch (100)", sh, rf));

    println!("\n=== Phase 8b Performance Comparison (Release): Self-Hosted .oven (VM) vs. Rust Reference ===");
    println!(
        "{:<32} {:>14} {:>14} {:>10}",
        "Workload", "SelfHosted ms", "RustRef ms", "Ratio"
    );
    println!("{}", "-".repeat(74));
    for (name, sh_ms, rf_ms) in &rows {
        let ratio = sh_ms / rf_ms.max(1e-6);
        println!(
            "{:<32} {:>11.3} ms {:>11.3} ms {:>9.2}x",
            name, sh_ms, rf_ms, ratio
        );
    }
}

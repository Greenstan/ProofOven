//! Phase 11 Step 7 (Wave 7) — Rust `ProofCertificateV3Correct` unit, tamper,
//! strict-JSON, digest and Lean-emitter tests mirroring
//! `lean/ProofOven/Kernel/CoreV3Correct.lean`.

use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3, check_correct_cert_v3_json, compose_derived_fwd, compose_derived_inv,
    correct_domains_within_exhaustive_budget, emit_lean_v3_correct_module, flatten_derived_rules,
    sanitize_lean_ident, CCMethod, CCScheme, CCKind, CDomain, CExpr, CorrectProof, DerivedRule,
    ProofCertificateV3Correct, CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
};

fn var(s: &str) -> CExpr {
    CExpr::Var(s.to_string())
}
fn nat(n: u64) -> CExpr {
    CExpr::NatLit(n)
}
fn add(a: CExpr, b: CExpr) -> CExpr {
    CExpr::Add(Box::new(a), Box::new(b))
}
fn sub(a: CExpr, b: CExpr) -> CExpr {
    CExpr::Sub(Box::new(a), Box::new(b))
}
fn xor(a: CExpr, b: CExpr) -> CExpr {
    CExpr::Xor(Box::new(a), Box::new(b))
}
fn mod_expr(a: CExpr, q: u64) -> CExpr {
    CExpr::Mod(Box::new(a), Box::new(nat(q)))
}
fn method(body: CExpr, params: &[&str]) -> CCMethod {
    CCMethod {
        params: params.iter().map(|s| s.to_string()).collect(),
        body,
        precondition: None,
    }
}
fn scheme(kind: CCKind, kd: CDomain, md: CDomain, enc: CExpr, dec: CExpr) -> CCScheme {
    CCScheme {
        scheme_name: "TestScheme".to_string(),
        kind,
        key_domain: kd,
        msg_domain: md,
        encrypt: method(enc, &["m", "k"]),
        decrypt: method(dec, &["c", "k"]),
    }
}
fn cert_for(core: CCScheme, proof: CorrectProof) -> ProofCertificateV3Correct {
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.to_string(),
        theorem_name: "TestScheme_correct".to_string(),
        scheme_name: core.scheme_name.clone(),
        scheme_kind: "SymEnc".to_string(),
        core_blake3: String::new(),
        core,
        proof,
    };
    cert.seal_core_blake3();
    cert
}

// ---------------------------------------------------------------------------
// 1. Finite small-domain exhaustion
// ---------------------------------------------------------------------------

fn shift_z5() -> CCScheme {
    scheme(
        CCKind::SymEnc,
        CDomain::Nat(5),
        CDomain::Nat(5),
        mod_expr(add(var("m"), var("k")), 5),
        mod_expr(sub(add(var("c"), nat(5)), var("k")), 5),
    )
}

fn shift_z5_bad() -> CCScheme {
    scheme(
        CCKind::SymEnc,
        CDomain::Nat(5),
        CDomain::Nat(5),
        mod_expr(add(var("m"), var("k")), 5),
        mod_expr(sub(add(add(var("c"), nat(5)), nat(1)), var("k")), 5),
    )
}

#[test]
fn exhaustive_accepts_honest_shift_and_rejects_wrong_decrypt() {
    let core = shift_z5();
    assert!(correct_domains_within_exhaustive_budget(&core));
    let cert = cert_for(core, CorrectProof::Exhaustive);
    let res = check_correct_cert_v3(&cert);
    assert!(res.accepted, "honest exhaustion cert rejected: {:?}", res.error);
    assert_eq!(res.proof_kind, "exhaustive");
    assert_eq!(res.theorem_name, "TestScheme_correct");
    assert_eq!(res.core_blake3, cert.core_blake3);

    let bad = cert_for(shift_z5_bad(), CorrectProof::Exhaustive);
    let bad_res = check_correct_cert_v3(&bad);
    assert!(!bad_res.accepted, "wrong decrypt accepted by exhaustion");
    let err = bad_res.error.unwrap_or_default();
    assert!(err.contains("not discharged") || err.contains("decrypt"), "{err}");
}

#[test]
fn exhaustive_rejects_oversized_domain_and_bad_proof_kind() {
    let big = scheme(
        CCKind::SymEnc,
        CDomain::Nat(1000),
        CDomain::Nat(1000),
        mod_expr(add(var("m"), var("k")), 1000),
        mod_expr(sub(add(var("c"), nat(1000)), var("k")), 1000),
    );
    assert!(!correct_domains_within_exhaustive_budget(&big));
    let cert = cert_for(big, CorrectProof::Exhaustive);
    assert!(!check_correct_cert_v3(&cert).accepted);

    // PKE / KEM are legitimately left as an extension point: structural rejection.
    let pke = scheme(
        CCKind::Pke,
        CDomain::Nat(5),
        CDomain::Nat(5),
        mod_expr(add(var("m"), var("k")), 5),
        mod_expr(sub(add(var("c"), nat(5)), var("k")), 5),
    );
    let pke_cert = cert_for(pke, CorrectProof::Exhaustive);
    assert!(!check_correct_cert_v3(&pke_cert).accepted);

    // Exhaustive budget boundary checks.
    let edge_ok = scheme(
        CCKind::SymEnc,
        CDomain::Nat(100_000),
        CDomain::Nat(1),
        var("m"),
        var("c"),
    );
    assert!(correct_domains_within_exhaustive_budget(&edge_ok));
    let edge_bad = scheme(
        CCKind::SymEnc,
        CDomain::Nat(100_001),
        CDomain::Nat(1),
        var("m"),
        var("c"),
    );
    assert!(!correct_domains_within_exhaustive_budget(&edge_bad));
}

// ---------------------------------------------------------------------------
// 2. Algebraic XOR/OTP and modular-additive proof families
// ---------------------------------------------------------------------------

fn assert_accepts(core: CCScheme, proof: CorrectProof) {
    let cert = cert_for(core, proof.clone());
    let res = check_correct_cert_v3(&cert);
    assert!(
        res.accepted,
        "proof {:?} rejected: {:?}",
        proof, res.error
    );
    let json = serde_json::to_string_pretty(&cert).unwrap();
    let json_res = check_correct_cert_v3_json(&json);
    assert!(json_res.accepted, "strict JSON rejected: {:?}", json_res.error);
    assert!(emit_lean_v3_correct_module(&cert).contains("checkProof_sound"));
}

#[test]
fn all_algebraic_proof_variants_accept_their_canonical_shapes() {
    // xorScalar
    assert_accepts(
        scheme(
            CCKind::SymEnc,
            CDomain::AnyNat,
            CDomain::AnyNat,
            xor(var("m"), var("k")),
            xor(var("c"), var("k")),
        ),
        CorrectProof::XorScalar,
    );

    // xorListScalarKey
    assert_accepts(
        scheme(
            CCKind::SymEnc,
            CDomain::Nat(256),
            CDomain::ListOf(Box::new(CDomain::Nat(256)), None),
            CExpr::MapList {
                var: "x".into(),
                list: Box::new(var("m")),
                body: Box::new(xor(var("x"), var("k"))),
            },
            CExpr::MapList {
                var: "x".into(),
                list: Box::new(var("c")),
                body: Box::new(xor(var("x"), var("k"))),
            },
        ),
        CorrectProof::XorListScalarKey,
    );

    // xorZipKey
    assert_accepts(
        scheme(
            CCKind::SymEnc,
            CDomain::ListOf(Box::new(CDomain::Nat(256)), Some(2)),
            CDomain::ListOf(Box::new(CDomain::Nat(256)), Some(2)),
            CExpr::ZipMap {
                var_a: "x".into(),
                var_b: "y".into(),
                list_a: Box::new(var("m")),
                list_b: Box::new(var("k")),
                body: Box::new(xor(var("x"), var("y"))),
            },
            CExpr::ZipMap {
                var_a: "x".into(),
                var_b: "y".into(),
                list_a: Box::new(var("c")),
                list_b: Box::new(var("k")),
                body: Box::new(xor(var("x"), var("y"))),
            },
        ),
        CorrectProof::XorZipKey,
    );

    // addModScalar
    assert_accepts(
        scheme(
            CCKind::SymEnc,
            CDomain::Nat(5),
            CDomain::Nat(5),
            CExpr::ModAdd(Box::new(var("k")), Box::new(var("m")), 5),
            CExpr::ModSub(Box::new(var("c")), Box::new(var("k")), 5),
        ),
        CorrectProof::AddModScalar(5),
    );

    // addModListScalarKey
    assert_accepts(
        scheme(
            CCKind::SymEnc,
            CDomain::Nat(26),
            CDomain::ListOf(Box::new(CDomain::Nat(26)), Some(4)),
            CExpr::MapList {
                var: "x".into(),
                list: Box::new(var("m")),
                body: Box::new(CExpr::ModAdd(
                    Box::new(var("k")),
                    Box::new(var("x")),
                    26,
                )),
            },
            CExpr::MapList {
                var: "x".into(),
                list: Box::new(var("c")),
                body: Box::new(CExpr::ModSub(
                    Box::new(var("x")),
                    Box::new(var("k")),
                    26,
                )),
            },
        ),
        CorrectProof::AddModListScalarKey(26),
    );

    // addModZipKey
    assert_accepts(
        scheme(
            CCKind::SymEnc,
            CDomain::ListOf(Box::new(CDomain::Nat(5)), Some(2)),
            CDomain::ListOf(Box::new(CDomain::Nat(5)), Some(2)),
            CExpr::ZipMap {
                var_a: "x".into(),
                var_b: "y".into(),
                list_a: Box::new(var("m")),
                list_b: Box::new(var("k")),
                body: Box::new(CExpr::ModAdd(
                    Box::new(var("x")),
                    Box::new(var("y")),
                    5,
                )),
            },
            CExpr::ZipMap {
                var_a: "x".into(),
                var_b: "y".into(),
                list_a: Box::new(var("c")),
                list_b: Box::new(var("k")),
                body: Box::new(CExpr::ModSub(
                    Box::new(var("x")),
                    Box::new(var("y")),
                    5,
                )),
            },
        ),
        CorrectProof::AddModZipKey(5),
    );
}

#[test]
fn algebraic_proofs_reject_wrong_decrypt_wrong_modulus_and_wrong_domain() {
    // Wrong decrypt shape for XOR zip.
    let bad_xor = scheme(
        CCKind::SymEnc,
        CDomain::ListOf(Box::new(CDomain::Nat(256)), Some(2)),
        CDomain::ListOf(Box::new(CDomain::Nat(256)), Some(2)),
        CExpr::ZipMap {
            var_a: "x".into(),
            var_b: "y".into(),
            list_a: Box::new(var("m")),
            list_b: Box::new(var("k")),
            body: Box::new(xor(var("x"), var("y"))),
        },
        CExpr::ZipMap {
            var_a: "x".into(),
            var_b: "y".into(),
            list_a: Box::new(var("c")),
            list_b: Box::new(var("k")),
            body: Box::new(xor(xor(var("x"), var("y")), nat(1))),
        },
    );
    assert!(!check_correct_cert_v3(&cert_for(bad_xor, CorrectProof::XorZipKey)).accepted);

    // Wrong modulus.
    let core = scheme(
        CCKind::SymEnc,
        CDomain::Nat(5),
        CDomain::Nat(5),
        CExpr::ModAdd(Box::new(var("k")), Box::new(var("m")), 5),
        CExpr::ModSub(Box::new(var("c")), Box::new(var("k")), 5),
    );
    assert!(!check_correct_cert_v3(&cert_for(core.clone(), CorrectProof::AddModScalar(7))).accepted);
    assert!(!check_correct_cert_v3(&cert_for(core.clone(), CorrectProof::AddModScalar(0))).accepted);

    // Message elements may equal but not exceed q for modular addition.
    let bad_domain = scheme(
        CCKind::SymEnc,
        CDomain::Nat(6),
        CDomain::Nat(5),
        CExpr::ModAdd(Box::new(var("k")), Box::new(var("m")), 5),
        CExpr::ModSub(Box::new(var("c")), Box::new(var("k")), 5),
    );
    // This is actually sound for k < 6? No: key domain Nat(6) includes 5 (<q? yes 5 < q? 5<5 false),
    // but AddModScalar only requires domainNatOnly keyDomain and msg below q, so it is sound.
    assert!(check_correct_cert_v3(&cert_for(bad_domain, CorrectProof::AddModScalar(5))).accepted);

    let bad_msg_domain = scheme(
        CCKind::SymEnc,
        CDomain::Nat(5),
        CDomain::Nat(6),
        CExpr::ModAdd(Box::new(var("k")), Box::new(var("m")), 5),
        CExpr::ModSub(Box::new(var("c")), Box::new(var("k")), 5),
    );
    assert!(!check_correct_cert_v3(&cert_for(bad_msg_domain, CorrectProof::AddModScalar(5))).accepted);
}

// ---------------------------------------------------------------------------
// 3. Strict JSON, digest binding, metadata and emitter
// ---------------------------------------------------------------------------

#[test]
fn strict_json_and_digest_binding_reject_tampering_and_unknown_fields() {
    let cert = cert_for(shift_z5(), CorrectProof::Exhaustive);
    let json = serde_json::to_string(&cert).unwrap();
    assert!(check_correct_cert_v3_json(&json).accepted);

    // Unknown field
    let unknown = json.replacen("{", "{\"extra\":123,", 1);
    assert!(!check_correct_cert_v3_json(&unknown).accepted);

    // Duplicate key
    let duplicate = json.replacen(
        "\"schema_version\":3,",
        "\"schema_version\":3,\"schema_version\":3,",
        1,
    );
    assert!(!check_correct_cert_v3_json(&duplicate).accepted);

    // Digest tamper
    let mut tampered = cert.clone();
    tampered.core_blake3 = "0".repeat(64);
    let tamper_res = check_correct_cert_v3(&tampered);
    assert!(!tamper_res.accepted);
    assert!(tamper_res.error.unwrap_or_default().contains("core_blake3"));

    // Metadata checks
    let mut wrong_schema = cert.clone();
    wrong_schema.schema_version = 2;
    assert!(!check_correct_cert_v3(&wrong_schema).accepted);

    let mut wrong_kind = cert.clone();
    wrong_kind.kind = "security".to_string();
    assert!(!check_correct_cert_v3(&wrong_kind).accepted);

    let mut wrong_name = cert.clone();
    wrong_name.theorem_name = "TestScheme_proof".to_string();
    assert!(!check_correct_cert_v3(&wrong_name).accepted);

    let mut mismatched_scheme = cert.clone();
    mismatched_scheme.scheme_name = "Other".to_string();
    assert!(!check_correct_cert_v3(&mismatched_scheme).accepted);

    // Malformed / trailing garbage JSON
    assert!(!check_correct_cert_v3_json("{}").accepted);
    assert!(!check_correct_cert_v3_json(&format!("{json} trailing")).accepted);
}

#[test]
fn lean_emitter_and_identifier_sanitizer() {
    let cert = cert_for(shift_z5(), CorrectProof::Exhaustive);
    let src = emit_lean_v3_correct_module(&cert);
    assert!(src.contains("import ProofOven.Kernel.CoreV3Correct"));
    assert!(src.contains("def TestScheme_correct_core : CCScheme"));
    assert!(src.contains("theorem TestScheme_correct : CorrectObligation TestScheme_correct_core"));
    assert!(src.contains("apply checkProof_sound TestScheme_correct_core TestScheme_correct_proof"));
    assert!(src.contains("#print axioms TestScheme_correct"));
    assert!(src.contains("(.nat 5)"));
    assert!(src.contains("CorrectProof := .exhaustive"));

    assert_eq!(sanitize_lean_ident("XorOtp_correct"), "XorOtp_correct");
    assert_eq!(sanitize_lean_ident("my-scheme.correct"), "my_scheme_correct");
    assert_eq!(sanitize_lean_ident("9lives"), "m9lives");
    assert_eq!(sanitize_lean_ident("theorem"), "po_theorem");
}


// ---------------------------------------------------------------------------
// 5. Derived inverse step rules (Tier C trace mirror)
// ---------------------------------------------------------------------------

fn derived_scheme(kd: CDomain, md: CDomain, rules: &[DerivedRule]) -> CCScheme {
    let enc = compose_derived_fwd(rules, var("m"));
    let dec = compose_derived_inv(rules, var("c"));
    scheme(CCKind::SymEnc, kd, md, enc, dec)
}

fn accept_derived(kd: CDomain, md: CDomain, rules: Vec<DerivedRule>) {
    let core = derived_scheme(kd, md, &rules);
    assert_accepts(core, CorrectProof::Derived { rules });
}

#[test]
fn derived_rules_cover_xor_mod_rotate_permute_sbox_feistel_and_swap() {
    accept_derived(
        CDomain::AnyNat,
        CDomain::AnyNat,
        vec![DerivedRule::XorScalar { other: var("k") }],
    );
    accept_derived(
        CDomain::ListOf(Box::new(CDomain::Nat(256)), Some(2)),
        CDomain::ListOf(Box::new(CDomain::Nat(256)), Some(2)),
        vec![DerivedRule::XorList { other: var("k") }],
    );
    accept_derived(
        CDomain::Nat(26),
        CDomain::Nat(26),
        vec![DerivedRule::AddMod { q: 26, other: var("k"), lhs_data: true }],
    );
    accept_derived(
        CDomain::Nat(26),
        CDomain::Nat(26),
        vec![DerivedRule::SubMod { q: 26, other: var("k"), lhs_data: true }],
    );
    accept_derived(
        CDomain::Nat(26),
        CDomain::Nat(26),
        vec![DerivedRule::SubMod { q: 26, other: var("k"), lhs_data: false }],
    );
    accept_derived(
        CDomain::Nat(26),
        CDomain::ListOf(Box::new(CDomain::Nat(26)), None),
        vec![DerivedRule::MapList {
            inner: Box::new(DerivedRule::AddMod {
                q: 26,
                other: var("k"),
                lhs_data: true,
            }),
        }],
    );
    accept_derived(
        CDomain::Nat(1),
        CDomain::ListOf(Box::new(CDomain::Nat(256)), None),
        vec![DerivedRule::RotList { left: true, amount: nat(1) }],
    );
    accept_derived(
        CDomain::Nat(1),
        CDomain::ListOf(Box::new(CDomain::Nat(256)), Some(3)),
        vec![DerivedRule::ReverseList],
    );
    accept_derived(
        CDomain::Nat(1),
        CDomain::ListOf(Box::new(CDomain::Nat(4)), Some(4)),
        vec![DerivedRule::Permute {
            perm: vec![1, 2, 0, 3],
            inv: vec![2, 0, 1, 3],
        }],
    );
    accept_derived(
        CDomain::Nat(2),
        CDomain::Nat(2),
        vec![DerivedRule::Sbox {
            table: vec![1, 0],
            inv_table: vec![1, 0],
        }],
    );
    accept_derived(
        CDomain::Nat(8),
        CDomain::Pair(Box::new(CDomain::Nat(8)), Box::new(CDomain::Nat(8))),
        vec![
            DerivedRule::Feistel { f: xor(var("__x"), var("k")) },
            DerivedRule::Feistel { f: xor(var("__x"), var("k")) },
        ],
    );
    accept_derived(
        CDomain::Nat(1),
        CDomain::Pair(Box::new(CDomain::Nat(2)), Box::new(CDomain::Nat(4))),
        vec![DerivedRule::SwapPair],
    );
    accept_derived(
        CDomain::Nat(4),
        CDomain::ListOf(Box::new(CDomain::Nat(4)), None),
        vec![
            DerivedRule::RotList { left: true, amount: nat(1) },
            DerivedRule::MapList {
                inner: Box::new(DerivedRule::AddMod {
                    q: 4,
                    other: var("k"),
                    lhs_data: true,
                }),
            },
        ],
    );
}

#[test]
fn derived_loop_flatten_reverses_values_and_substitutes_var() {
    let loop_rule = DerivedRule::Loop {
        values: vec![0, 1],
        var: "r".to_string(),
        body: vec![DerivedRule::XorScalar {
            other: CExpr::Index(Box::new(var("k")), Box::new(var("r"))),
        }],
    };
    let flat = flatten_derived_rules(&[loop_rule]);
    assert_eq!(flat.len(), 2);
    match &flat[0] {
        DerivedRule::XorScalar { other } => {
            assert_eq!(
                other,
                &CExpr::Index(Box::new(var("k")), Box::new(nat(1)))
            );
        }
        _ => panic!("unexpected flattened rule"),
    }
    match &flat[1] {
        DerivedRule::XorScalar { other } => {
            assert_eq!(
                other,
                &CExpr::Index(Box::new(var("k")), Box::new(nat(0)))
            );
        }
        _ => panic!("unexpected flattened rule"),
    }
}

#[test]
fn derived_mutated_step_and_unsupported_rules_rejected_by_rust_and_strict_json() {
    // Mutate an Sbox inverse table on an otherwise honest certificate.
    let rules = vec![DerivedRule::Sbox {
        table: vec![1, 0],
        inv_table: vec![1, 0],
    }];
    let core = derived_scheme(CDomain::Nat(2), CDomain::Nat(2), &rules);
    let mut cert = cert_for(core, CorrectProof::Derived { rules });
    if let CorrectProof::Derived { rules } = &mut cert.proof {
        if let DerivedRule::Sbox { inv_table, .. } = &mut rules[0] {
            *inv_table = vec![0, 1];
        } else {
            panic!("expected sbox rule");
        }
    }
    assert!(!check_correct_cert_v3(&cert).accepted);
    let json = serde_json::to_string(&cert).unwrap();
    assert!(!check_correct_cert_v3_json(&json).accepted);

    // Mutate a rotated step's direction; body equality and domain chain fail.
    let rules = vec![DerivedRule::RotList { left: true, amount: nat(1) }];
    let core = derived_scheme(
        CDomain::Nat(1),
        CDomain::ListOf(Box::new(CDomain::Nat(256)), None),
        &rules,
    );
    let mut cert = cert_for(core, CorrectProof::Derived { rules });
    if let CorrectProof::Derived { rules } = &mut cert.proof {
        rules[0] = DerivedRule::RotList { left: false, amount: nat(1) };
    }
    assert!(!check_correct_cert_v3(&cert).accepted);

    // Reverse the order of a composed step list while leaving core fixed.
    let rules = vec![
        DerivedRule::RotList { left: true, amount: nat(1) },
        DerivedRule::MapList {
            inner: Box::new(DerivedRule::AddMod {
                q: 4,
                other: var("k"),
                lhs_data: true,
            }),
        },
    ];
    let core = derived_scheme(
        CDomain::Nat(4),
        CDomain::ListOf(Box::new(CDomain::Nat(4)), None),
        &rules,
    );
    let mut cert = cert_for(core, CorrectProof::Derived { rules });
    if let CorrectProof::Derived { rules } = &mut cert.proof {
        rules.reverse();
    }
    assert!(!check_correct_cert_v3(&cert).accepted);

    // Unsupported and Loop rules must fail closed at the kernel checker.
    let core = derived_scheme(CDomain::Nat(26), CDomain::Nat(26), &[]);
    let unsupported = cert_for(core.clone(), CorrectProof::Derived {
        rules: vec![DerivedRule::Unsupported],
    });
    assert!(!check_correct_cert_v3(&unsupported).accepted);
    let looped = cert_for(core, CorrectProof::Derived {
        rules: vec![DerivedRule::Loop {
            values: vec![0],
            var: "r".to_string(),
            body: vec![DerivedRule::SwapPair],
        }],
    });
    assert!(!check_correct_cert_v3(&looped).accepted);
    let _ = var("");
}


#[test]
fn derived_body_mismatch_and_dropped_rule_are_rejected() {
    let rules = vec![
        DerivedRule::RotList { left: true, amount: nat(1) },
        DerivedRule::MapList {
            inner: Box::new(DerivedRule::AddMod {
                q: 4,
                other: var("k"),
                lhs_data: true,
            }),
        },
    ];
    let kd = CDomain::Nat(4);
    let md = CDomain::ListOf(Box::new(CDomain::Nat(4)), None);
    let honest_core = derived_scheme(kd.clone(), md.clone(), &rules);
    assert!(check_correct_cert_v3(&cert_for(
        honest_core.clone(),
        CorrectProof::Derived { rules: rules.clone() }
    ))
    .accepted);

    // Derived decrypt body does not equal composeDerivedInv(rules).
    let mut bad_dec = honest_core.clone();
    bad_dec.decrypt.body = bad_dec.encrypt.body.clone();
    let cert = cert_for(bad_dec, CorrectProof::Derived { rules: rules.clone() });
    assert!(!check_correct_cert_v3(&cert).accepted);
    let json = serde_json::to_string(&cert).unwrap();
    assert!(!check_correct_cert_v3_json(&json).accepted);

    // Real encrypt body but proof drops one step: canonical body mismatch.
    let dropped_rules = vec![rules[0].clone()];
    let cert = cert_for(
        honest_core.clone(),
        CorrectProof::Derived { rules: dropped_rules.clone() },
    );
    assert!(!check_correct_cert_v3(&cert).accepted);
    let json = serde_json::to_string(&cert).unwrap();
    assert!(!check_correct_cert_v3_json(&json).accepted);

    // A forged certificate can be internally self-consistent with a dropped
    // rule; source binding must catch it (tested at the CLI layer). At the
    // certcheck layer, any mismatch between encrypt body and composeFwd fails.
    let mut bad_enc = honest_core;
    bad_enc.encrypt.body = var("m");
    let cert = cert_for(bad_enc, CorrectProof::Derived { rules });
    assert!(!check_correct_cert_v3(&cert).accepted);
}

#[test]
fn rt3_2_3_exhaustive_list_len_cap_matches_lean_and_rejects_10000() {
    use proofoven_certcheck::core_v3_correct::MAX_EXHAUSTIVE_LIST_LEN;

    // Boundary: ListOf(Nat(1), MAX_EXHAUSTIVE_LIST_LEN) accepts cleanly in Rust & Lean.
    let at_cap = scheme(
        CCKind::Codec,
        CDomain::Nat(1),
        CDomain::ListOf(Box::new(CDomain::Nat(1)), Some(MAX_EXHAUSTIVE_LIST_LEN)),
        var("m"),
        var("c"),
    );
    let mut cert_at_cap = cert_for(at_cap, CorrectProof::Exhaustive);
    cert_at_cap.scheme_kind = "Codec".into();
    cert_at_cap.seal_core_blake3();
    assert!(
        check_correct_cert_v3(&cert_at_cap).accepted,
        "RT3-2-3: ListOf(Nat(1), {MAX_EXHAUSTIVE_LIST_LEN}) must accept"
    );

    // Just over cap: ListOf(Nat(1), MAX_EXHAUSTIVE_LIST_LEN + 1) rejects identically in Rust & Lean.
    let over_cap = scheme(
        CCKind::Codec,
        CDomain::Nat(1),
        CDomain::ListOf(Box::new(CDomain::Nat(1)), Some(MAX_EXHAUSTIVE_LIST_LEN + 1)),
        var("m"),
        var("c"),
    );
    let mut cert_over = cert_for(over_cap, CorrectProof::Exhaustive);
    cert_over.scheme_kind = "Codec".into();
    cert_over.seal_core_blake3();
    assert!(
        !check_correct_cert_v3(&cert_over).accepted,
        "RT3-2-3: ListOf(Nat(1), {}) must reject",
        MAX_EXHAUSTIVE_LIST_LEN + 1
    );

    // Exact RT3-2-3 reproducer: ListOf(Nat(1), 10000) MUST reject (no Rust/Lean divergence!).
    let rt3_2_3 = scheme(
        CCKind::Codec,
        CDomain::Nat(1),
        CDomain::ListOf(Box::new(CDomain::Nat(1)), Some(10_000)),
        var("m"),
        var("c"),
    );
    let mut cert_10000 = cert_for(rt3_2_3, CorrectProof::Exhaustive);
    cert_10000.scheme_kind = "Codec".into();
    cert_10000.seal_core_blake3();
    assert!(
        !check_correct_cert_v3(&cert_10000).accepted,
        "RT3-2-3: ListOf(Nat(1), 10000) MUST reject to match Lean 4 kernel without stack overflow"
    );
}

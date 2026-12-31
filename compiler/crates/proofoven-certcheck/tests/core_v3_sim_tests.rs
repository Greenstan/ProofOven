//! Integration tests for Spec 15 Slice 3 — Isolated-Simulator Simulation Proofs
//! (`Gate G-S3`: OTP Channel realizing `F_SMT` & Shamir 2-of-3 Passive realizing `F_SecretShare`).

use proofoven_certcheck::core_v3_sim::{
    check_sim_cert_v3, check_sim_cert_v3_json, compute_sim_v3_blake3, emit_lean_v3_sim_module,
    eval_sim_val_dist_rust, eval_sim_view_dist_rust, sim_is_isolated, total_variation_distance,
    total_variation_distance_vals, CorruptionCaseCert, ProofCertificateV3Sim, SimExpr, SimStepV3,
    SIM_V3_KIND, SIM_V3_SCHEMA_VERSION,
};

fn honest_otp_cert() -> ProofCertificateV3Sim {
    let mut cert = ProofCertificateV3Sim {
        schema_version: SIM_V3_SCHEMA_VERSION,
        kind: SIM_V3_KIND.to_string(),
        theorem_name: "otp_realizes_f_smt".to_string(),
        protocol_name: "OTPChannel".to_string(),
        functionality_name: "F_SMT".to_string(),
        modulus: 256,
        total_parties: 2,
        threshold: 0,
        declared_leakage: vec!["msg_len".to_string()],
        cases: vec![CorruptionCaseCert {
            case_name: "passive_eavesdropper".to_string(),
            corrupted_parties: vec![],
            real_sample_var: "k".to_string(),
            sim_sample_var: "r".to_string(),
            real_view: SimExpr::Pair {
                a: Box::new(SimExpr::Leakage {
                    name: "msg_len".to_string(),
                }),
                b: Box::new(SimExpr::ModAdd {
                    a: Box::new(SimExpr::HonestInput {
                        party: "S".to_string(),
                    }),
                    b: Box::new(SimExpr::SampleVar {
                        name: "k".to_string(),
                    }),
                }),
            },
            sim_view: SimExpr::Pair {
                a: Box::new(SimExpr::Leakage {
                    name: "msg_len".to_string(),
                }),
                b: Box::new(SimExpr::SampleVar {
                    name: "r".to_string(),
                }),
            },
            step: SimStepV3::PairRight {
                step: Box::new(SimStepV3::OtpUniformMask {
                    honest_party: "S".to_string(),
                }),
            },
        }],
        sim_blake3: String::new(),
    };
    cert.seal_sim_blake3();
    cert
}

fn shamir_case(name: &str, party_idx: u64, inv_idx: u64) -> CorruptionCaseCert {
    CorruptionCaseCert {
        case_name: name.to_string(),
        corrupted_parties: vec![party_idx],
        real_sample_var: "a1".to_string(),
        sim_sample_var: "r".to_string(),
        real_view: SimExpr::ModAdd {
            a: Box::new(SimExpr::HonestInput {
                party: "D".to_string(),
            }),
            b: Box::new(SimExpr::ModMul {
                a: Box::new(SimExpr::SampleVar {
                    name: "a1".to_string(),
                }),
                b: Box::new(SimExpr::ConstNat { v: party_idx }),
            }),
        },
        sim_view: SimExpr::SampleVar {
            name: "r".to_string(),
        },
        step: SimStepV3::ShamirLinearMask {
            honest_party: "D".to_string(),
            party_idx,
            inv_idx,
        },
    }
}

fn honest_shamir_2of3_cert() -> ProofCertificateV3Sim {
    let mut cert = ProofCertificateV3Sim {
        schema_version: SIM_V3_SCHEMA_VERSION,
        kind: SIM_V3_KIND.to_string(),
        theorem_name: "shamir_2of3_realizes_f_secretshare".to_string(),
        protocol_name: "Shamir2of3Passive".to_string(),
        functionality_name: "F_SecretShare".to_string(),
        modulus: 7,
        total_parties: 3,
        threshold: 1,
        declared_leakage: vec![],
        cases: vec![
            shamir_case("corrupt_P1", 1, 1),
            shamir_case("corrupt_P2", 2, 4),
            shamir_case("corrupt_P3", 3, 5),
        ],
        sim_blake3: String::new(),
    };
    cert.seal_sim_blake3();
    cert
}

#[test]
fn honest_otp_f_smt_passes_cert_and_json_and_zero_tvd() {
    let cert = honest_otp_cert();
    let res = check_sim_cert_v3(&cert);
    assert!(res.accepted, "honest OTP must pass: {:?}", res.error);
    assert_eq!(res.cases_checked, 1);
    assert_eq!(res.sim_blake3, compute_sim_v3_blake3(&cert));

    let json = serde_json::to_string(&cert).expect("serialize OTP cert");
    let json_res = check_sim_cert_v3_json(&json);
    assert!(
        json_res.accepted,
        "honest OTP JSON must pass: {:?}",
        json_res.error
    );

    // Exact finite distribution verification: TVD == 0.0 across EVERY secret s in 0..q.
    let q = 17u64;
    let leak = 4u64;
    let c = &cert.cases[0];
    let sim_hist = eval_sim_view_dist_rust(q, 0, leak, &c.sim_view);
    let sim_vals = eval_sim_val_dist_rust(q, 0, leak, &c.sim_view);
    assert_eq!(sim_hist, vec![1u64; q as usize]);

    for secret in 0..q {
        let real_hist = eval_sim_view_dist_rust(q, secret, leak, &c.real_view);
        assert_eq!(real_hist, sim_hist);
        assert_eq!(total_variation_distance(&real_hist, &sim_hist), 0.0);

        let real_vals = eval_sim_val_dist_rust(q, secret, leak, &c.real_view);
        assert_eq!(total_variation_distance_vals(&real_vals, &sim_vals), 0.0);
    }
}

#[test]
fn honest_shamir_2of3_passes_cert_and_json_and_zero_tvd() {
    let cert = honest_shamir_2of3_cert();
    let res = check_sim_cert_v3(&cert);
    assert!(
        res.accepted,
        "honest Shamir 2-of-3 must pass: {:?}",
        res.error
    );
    assert_eq!(res.cases_checked, 3);
    assert_eq!(res.sim_blake3, compute_sim_v3_blake3(&cert));

    let json = serde_json::to_string(&cert).expect("serialize Shamir cert");
    let json_res = check_sim_cert_v3_json(&json);
    assert!(
        json_res.accepted,
        "honest Shamir 2-of-3 JSON must pass: {:?}",
        json_res.error
    );

    // Exact finite distribution verification across all 3 corrupted parties and all secrets s in 0..7.
    let q = cert.modulus;
    for c in &cert.cases {
        let sim_hist = eval_sim_view_dist_rust(q, 0, 0, &c.sim_view);
        assert_eq!(sim_hist, vec![1u64; q as usize]);
        for secret in 0..q {
            let real_hist = eval_sim_view_dist_rust(q, secret, 0, &c.real_view);
            assert_eq!(real_hist, sim_hist);
            assert_eq!(total_variation_distance(&real_hist, &sim_hist), 0.0);
        }
    }
}

#[test]
fn mutant_1_mf04_otp_without_pad_rejected_and_tvd_is_one() {
    let mut cert = honest_otp_cert();
    cert.cases[0].real_view = SimExpr::HonestInput {
        party: "S".to_string(),
    };
    cert.cases[0].sim_view = SimExpr::SampleVar {
        name: "r".to_string(),
    };
    cert.cases[0].step = SimStepV3::OtpUniformMask {
        honest_party: "S".to_string(),
    };
    cert.seal_sim_blake3();

    let res = check_sim_cert_v3(&cert);
    assert!(!res.accepted, "mf04 unpadded OTP must be rejected");

    // Finite-view distinguishability: different secrets have disjoint supports -> TVD == 1.0!
    let q = 7u64;
    let dist_s0 = eval_sim_view_dist_rust(q, 0, 0, &cert.cases[0].real_view);
    let dist_s1 = eval_sim_view_dist_rust(q, 1, 0, &cert.cases[0].real_view);
    assert_eq!(dist_s0, vec![7, 0, 0, 0, 0, 0, 0]);
    assert_eq!(dist_s1, vec![0, 7, 0, 0, 0, 0, 0]);
    assert!((total_variation_distance(&dist_s0, &dist_s1) - 1.0).abs() < 1e-12);

    // And against the uniform simulator, TVD = (q - 1) / q > 0.85.
    let sim_dist = eval_sim_view_dist_rust(q, 0, 0, &cert.cases[0].sim_view);
    let tvd_real_sim = total_variation_distance(&dist_s0, &sim_dist);
    assert!((tvd_real_sim - (6.0 / 7.0)).abs() < 1e-12);
}

#[test]
fn mutant_2_mf05_missing_corruption_case_rejected() {
    let mut cert = honest_shamir_2of3_cert();
    cert.cases.pop(); // Keep only P1 and P2; drop P3!
    cert.seal_sim_blake3();

    let res = check_sim_cert_v3(&cert);
    assert!(
        !res.accepted,
        "mf05 missing corruption case P3 must be rejected"
    );
    assert!(
        res.error
            .as_deref()
            .unwrap_or("")
            .contains("missing required passive corruption case"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn mutant_3_simulator_reading_honest_input_rejected() {
    let mut cert = honest_otp_cert();
    cert.cases[0].sim_view = SimExpr::HonestInput {
        party: "S".to_string(),
    };
    cert.seal_sim_blake3();

    assert!(!sim_is_isolated(
        &cert.declared_leakage,
        &cert.cases[0].sim_view
    ));
    let res = check_sim_cert_v3(&cert);
    assert!(
        !res.accepted,
        "simulator reading honest input must be rejected"
    );
    assert!(
        res.error.as_deref().unwrap_or("").contains("isolation"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn mutant_4_simulator_undeclared_leakage_rejected() {
    // Even if real_view and sim_view share the same undeclared leakage pair so the inner
    // uniform-mask step would succeed, sim_is_isolated MUST reject undeclared leakage!
    let mut cert = honest_otp_cert();
    cert.cases[0].real_view = SimExpr::Pair {
        a: Box::new(SimExpr::Leakage {
            name: "secret_msb".to_string(),
        }),
        b: Box::new(SimExpr::ModAdd {
            a: Box::new(SimExpr::HonestInput {
                party: "S".to_string(),
            }),
            b: Box::new(SimExpr::SampleVar {
                name: "k".to_string(),
            }),
        }),
    };
    cert.cases[0].sim_view = SimExpr::Pair {
        a: Box::new(SimExpr::Leakage {
            name: "secret_msb".to_string(),
        }),
        b: Box::new(SimExpr::SampleVar {
            name: "r".to_string(),
        }),
    };
    cert.seal_sim_blake3();

    assert!(!sim_is_isolated(
        &cert.declared_leakage,
        &cert.cases[0].sim_view
    ));
    let res = check_sim_cert_v3(&cert);
    assert!(
        !res.accepted,
        "simulator using undeclared leakage must be rejected"
    );
    assert!(
        res.error.as_deref().unwrap_or("").contains("isolation"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn digest_tamper_rejected() {
    let mut cert = honest_otp_cert();
    // Tamper with a single hex char in sim_blake3.
    let mut chars: Vec<char> = cert.sim_blake3.chars().collect();
    chars[0] = if chars[0] == 'a' { 'b' } else { 'a' };
    cert.sim_blake3 = chars.into_iter().collect();

    let res = check_sim_cert_v3(&cert);
    assert!(!res.accepted, "tampered sim_blake3 must be rejected");
    assert!(
        res.error
            .as_deref()
            .unwrap_or("")
            .contains("sim_blake3 mismatch"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn json_duplicate_key_and_unknown_field_rejected() {
    let cert = honest_otp_cert();
    let json = serde_json::to_string(&cert).expect("serialize");

    // Duplicate top-level key `"modulus"` injected into raw JSON.
    let dup_json = json.replacen(
        "\"modulus\":256",
        "\"modulus\":256,\"modulus\":256",
        1,
    );
    let dup_res = check_sim_cert_v3_json(&dup_json);
    assert!(
        !dup_res.accepted,
        "duplicate JSON key must be rejected by strict prescan"
    );
    assert!(
        dup_res
            .error
            .as_deref()
            .unwrap_or("")
            .contains("strict JSON prescan"),
        "unexpected error: {:?}",
        dup_res.error
    );

    // Unknown field injected into JSON must be rejected by deny_unknown_fields.
    let unknown_json = json.replacen(
        "\"modulus\":256",
        "\"modulus\":256,\"extra_field\":true",
        1,
    );
    let unknown_res = check_sim_cert_v3_json(&unknown_json);
    assert!(
        !unknown_res.accepted,
        "unknown JSON field must be rejected"
    );
}

#[test]
fn shamir_bad_modular_inverse_rejected() {
    let mut cert = honest_shamir_2of3_cert();
    // Corrupt inverse witness for P2: 2 * 3 = 6 != 1 (mod 7).
    cert.cases[1].step = SimStepV3::ShamirLinearMask {
        honest_party: "D".to_string(),
        party_idx: 2,
        inv_idx: 3,
    };
    cert.seal_sim_blake3();

    let res = check_sim_cert_v3(&cert);
    assert!(
        !res.accepted,
        "Shamir step with invalid modular inverse must be rejected"
    );
}

#[test]
fn emit_lean_v3_sim_module_produces_complete_kernel_proof() {
    let otp_lean = emit_lean_v3_sim_module(&honest_otp_cert());
    assert!(otp_lean.contains("import ProofOven.Kernel.CoreV3Sim"));
    assert!(otp_lean.contains("def cert : SimCertV3 :="));
    assert!(otp_lean.contains("theorem cert_valid : checkSimCertV3 cert = true := by decide"));
    assert!(otp_lean.contains("checkSimCertV3_sound cert cert_valid"));
    assert!(otp_lean.contains("#print axioms security_theorem"));

    let shamir_lean = emit_lean_v3_sim_module(&honest_shamir_2of3_cert());
    assert!(shamir_lean.contains(".shamirLinearMask \"D\" 1 1"));
    assert!(shamir_lean.contains(".shamirLinearMask \"D\" 2 4"));
    assert!(shamir_lean.contains(".shamirLinearMask \"D\" 3 5"));
}

#[test]
fn rt_w14_16_forged_threshold2_single_mask_shamir_rejected() {
    // All C(5, 2) = 10 subsets over Z_17 using a single mask r and party_idx = 3 (3 * 6 = 1 mod 17),
    // even for subsets like [1, 2] where 3 is not even corrupted and threshold == 2.
    let mut cases = Vec::new();
    for i in 1u64..=5 {
        for j in (i + 1)..=5 {
            cases.push(CorruptionCaseCert {
                case_name: format!("corrupt_{i}_{j}"),
                corrupted_parties: vec![i, j],
                real_sample_var: "a1".to_string(),
                sim_sample_var: "r".to_string(),
                real_view: SimExpr::ModAdd {
                    a: Box::new(SimExpr::HonestInput {
                        party: "D".to_string(),
                    }),
                    b: Box::new(SimExpr::ModMul {
                        a: Box::new(SimExpr::SampleVar {
                            name: "a1".to_string(),
                        }),
                        b: Box::new(SimExpr::ConstNat { v: 3 }),
                    }),
                },
                sim_view: SimExpr::SampleVar {
                    name: "r".to_string(),
                },
                step: SimStepV3::ShamirLinearMask {
                    honest_party: "D".to_string(),
                    party_idx: 3,
                    inv_idx: 6,
                },
            });
        }
    }
    let mut forged = ProofCertificateV3Sim {
        schema_version: SIM_V3_SCHEMA_VERSION,
        kind: SIM_V3_KIND.to_string(),
        theorem_name: "forged_t2_shamir".to_string(),
        protocol_name: "Shamir3of5".to_string(),
        functionality_name: "F_SecretShare".to_string(),
        modulus: 17,
        total_parties: 5,
        threshold: 2,
        declared_leakage: vec![],
        cases,
        sim_blake3: String::new(),
    };
    forged.seal_sim_blake3();
    let res = check_sim_cert_v3(&forged);
    assert!(
        !res.accepted,
        "RT-W14-16: forged t=2 single-mask Shamir cert must be rejected"
    );

    // Also reject threshold == 1 when party_idx does not match corrupted_parties.
    let mut mismatched = honest_shamir_2of3_cert();
    mismatched.cases[0].corrupted_parties = vec![1];
    mismatched.cases[0].real_view = SimExpr::ModAdd {
        a: Box::new(SimExpr::HonestInput {
            party: "D".to_string(),
        }),
        b: Box::new(SimExpr::ModMul {
            a: Box::new(SimExpr::SampleVar {
                name: "a1".to_string(),
            }),
            b: Box::new(SimExpr::ConstNat { v: 2 }),
        }),
    };
    mismatched.cases[0].step = SimStepV3::ShamirLinearMask {
        honest_party: "D".to_string(),
        party_idx: 2,
        inv_idx: 4,
    };
    mismatched.seal_sim_blake3();
    let res_mismatch = check_sim_cert_v3(&mismatched);
    assert!(
        !res_mismatch.accepted,
        "RT-W14-16: Shamir party_idx not matching corrupted_parties must be rejected"
    );

    // Valid threshold == 1, n == 3 Shamir cert remains accepted.
    assert!(check_sim_cert_v3(&honest_shamir_2of3_cert()).accepted);
}

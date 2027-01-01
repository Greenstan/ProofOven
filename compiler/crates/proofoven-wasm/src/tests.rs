#![cfg(test)]

use super::*;
use proofoven_certcheck::check_certificate_json;

#[test]
fn wasm_verify_cert_byte_identical_parity_with_certcheck() {
    let l3_src = r#"
level L3
game Real_Mask:
  k <-$ Bits(256)
  y = (x xor k) xor k
  return y

game Ideal_Mask:
  k <-$ Bits(256)
  y = x
  return y

theorem mask_cancel_wasm
  claim: Real_Mask ~= Ideal_Mask
  bound: 0
proof:
  Real_Mask ~> Ideal_Mask by egg | loss: 0
"#;
    let baked_json = bake_and_certify_rust(l3_src, false);
    let baked: serde_json::Value = serde_json::from_str(&baked_json).expect("valid JSON");
    assert_eq!(baked["ok"], true, "baked: {baked}");
    // Spec 15 F1: interim L3 verdict is Proofed (not Baked) until V3 semantic certificates land.
    assert_eq!(baked["verdict"], "Proofed");
    assert_eq!(baked["certified_rust"], false);
    assert_eq!(baked["cert_results"][0]["accepted"], true);

    // Extract canonical certificate JSON and assert byte-identical parity with `proofoven_certcheck::check_certificate_json`.
    let valid_cert_json = serde_json::to_string(&baked["certificates"][0]).unwrap();
    let direct_valid = serde_json::to_string(&check_certificate_json(&valid_cert_json)).unwrap();
    let wasm_valid = verify_cert(&valid_cert_json);
    assert_eq!(
        wasm_valid, direct_valid,
        "proofoven_wasm::verify_cert must be byte-identical to proofoven_certcheck::check_certificate_json on valid cert"
    );

    // Tamper certificate (mutate claimed_bound to 0 without resealing) and verify byte-identical rejection.
    let mut tampered_val = baked["certificates"][0].clone();
    tampered_val["rigor_level"] = serde_json::json!("L2");
    let tampered_json = serde_json::to_string(&tampered_val).unwrap();
    let direct_tampered =
        serde_json::to_string(&check_certificate_json(&tampered_json)).unwrap();
    let wasm_tampered = verify_cert(&tampered_json);
    assert_eq!(
        wasm_tampered, direct_tampered,
        "proofoven_wasm::verify_cert must be byte-identical to proofoven_certcheck::check_certificate_json on tampered cert"
    );
    let parsed_tampered: serde_json::Value = serde_json::from_str(&wasm_tampered).unwrap();
    assert_eq!(parsed_tampered["accepted"], false);
    assert_eq!(parsed_tampered["diagnostic_code"], "E_CERT_RIGOR_LEVEL");

    // Malformed JSON byte-identical parity.
    let malformed = "{not valid json";
    let direct_mal = serde_json::to_string(&check_certificate_json(malformed)).unwrap();
    let wasm_mal = verify_cert(malformed);
    assert_eq!(wasm_mal, direct_mal);
}

#[test]
fn wasm_bake_and_certify_rust_rejects_l3_admit() {
    let admit_src = r#"
level L3
theorem broken_admit_l3
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by admit("unproved gap")
"#;
    let out: serde_json::Value =
        serde_json::from_str(&bake_and_certify_rust(admit_src, false)).expect("valid JSON");
    assert_eq!(out["certified_rust"], false);
    assert_ne!(out["verdict"], "Baked");
}

#[test]
fn wasm_resolve_handles_positive_quantum_impossible_and_laws() {
    let pos_src = r#"
level L1
stub Channel : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]
  view: [stateless, public_nonce]
  law roundtrip(k, n, m, ad): dec(k, n, enc(k, n, m, ad), ad) == m
  law nonce96: nonce_len == 96
"#;
    let out: serde_json::Value =
        serde_json::from_str(&resolve(pos_src, false, true)).expect("valid JSON");
    assert_eq!(out["ok"], true);
    assert_eq!(out["quantum"], true);
    let cands = out["entries"][0]["outcome"]["candidates"].as_array().unwrap();
    assert!(cands.iter().any(|c| c["name"] == "ChaCha20_Poly1305"));
    assert!(!cands.iter().any(|c| c["name"] == "Ascon"));

    let imp_src = r#"
level L1
stub Bad:
  properties: [DETERMINISTIC, IND_CPA]
"#;
    let imp: serde_json::Value =
        serde_json::from_str(&resolve(imp_src, false, false)).expect("valid JSON");
    assert_eq!(imp["ok"], false);
    assert_eq!(imp["entries"][0]["outcome"]["code"], "E_RESOLVE_IMPOSSIBLE_SPEC");
}

#[test]
fn wasm_trace_equiv_distinguishes_key_leak_and_accepts_indist() {
    let eq_src = r#"level L1
protocol SecureEncDiff:
  round 1:
    Alice:
      k <-$ Z_q
      r <-$ Z_q
      ct = senc(diff((m0, r), (m1, r)), k)
    Alice -> Bob: ct
"#;
    let eq: serde_json::Value =
        serde_json::from_str(&trace_equiv(eq_src)).expect("valid JSON");
    assert_eq!(eq["ok"], true);
    assert_eq!(eq["all_equivalent"], true);

    let leak_src = r#"level L1
protocol BrokenHashDiff:
  round 1:
    Alice:
      tag = H(diff(m0, m1))
    Alice -> Bob: tag
"#;
    let leak: serde_json::Value =
        serde_json::from_str(&trace_equiv(leak_src)).expect("valid JSON");
    assert_eq!(leak["ok"], true);
    assert_eq!(leak["all_equivalent"], false);
    assert_eq!(leak["entries"][0]["status"], "distinguished");
}

#[test]
fn s17_a_05_bake_l2_and_certify_rust_fail_closed_on_stage1_errors() {
    // 1. Stage 1 type/undefined-identifier error (`Raw`): must NEVER return ok: true / "Proofed".
    let ill_typed = r#"
level L2
fn broken(x: Int) -> Int:
  return undefined_var + x
"#;
    let l2_raw: serde_json::Value =
        serde_json::from_str(&bake_l2(ill_typed, 128.0, false)).expect("valid JSON");
    assert_eq!(l2_raw["ok"], false, "bake_l2 must fail closed on Stage 1 error: {l2_raw}");
    assert_ne!(l2_raw["verdict"], "Proofed");
    assert_ne!(l2_raw["verdict"], "Baked");
    assert!(l2_raw["lean_code"].is_null(), "failing bake_l2 must not emit lean_code");

    let rust_raw: serde_json::Value =
        serde_json::from_str(&bake_and_certify_rust(ill_typed, false)).expect("valid JSON");
    assert_eq!(rust_raw["ok"], false, "bake_and_certify_rust must fail closed: {rust_raw}");
    assert_eq!(rust_raw["certified_rust"], false);
    assert_ne!(rust_raw["verdict"], "Proofed");
    assert_ne!(rust_raw["verdict"], "Baked");

    // 2. Stage 1 `Burnt` error (`E_TYPE_NONCE_REUSE` two-time pad):
    // previously dropped by BOTH `bake_l2` and `bake_and_certify_rust`!
    let nonce_reuse = r#"
level L2
fn ttp(m1: Bits(128), m2: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  return (c1, c2)
"#;
    let l2_burnt: serde_json::Value =
        serde_json::from_str(&bake_l2(nonce_reuse, 128.0, false)).expect("valid JSON");
    assert_eq!(l2_burnt["ok"], false, "bake_l2 must fail closed on Stage 1 Burnt: {l2_burnt}");
    assert_eq!(l2_burnt["verdict"], "Burnt");
    assert!(l2_burnt["lean_code"].is_null());

    let rust_burnt: serde_json::Value =
        serde_json::from_str(&bake_and_certify_rust(nonce_reuse, false)).expect("valid JSON");
    assert_eq!(
        rust_burnt["ok"], false,
        "bake_and_certify_rust must fold Stage 1 Burnt errors: {rust_burnt}"
    );
    assert_eq!(rust_burnt["verdict"], "Burnt");
    assert_eq!(rust_burnt["certified_rust"], false);
}

#[test]
fn s17_a_05_bake_l2_runs_stage2_l1_falsifier_on_broken_cipher() {
    // Broken 8-bit toy cipher with ZERO Stage 1 errors: Stage 2 L1 falsifier (`BRK-22`)
    // MUST catch it and burn the specification instead of returning `ok: true` / `"Proofed"`.
    let broken_cipher = r#"
level L2
fn toy_enc(k: Byte, m: Byte) -> Byte:
  return ((m xor k) + 90) % 256
"#;
    let chk: serde_json::Value =
        serde_json::from_str(&check(broken_cipher)).expect("valid JSON");
    assert_eq!(
        chk["ok"], true,
        "fixture must pass Stage 1 cleanly so Stage 2 is exercised: {chk}"
    );

    let l2_out: serde_json::Value =
        serde_json::from_str(&bake_l2(broken_cipher, 128.0, false)).expect("valid JSON");
    assert_eq!(
        l2_out["ok"], false,
        "bake_l2 must run Stage 2 L1 falsifier and fail closed on broken cipher: {l2_out}"
    );
    assert_eq!(l2_out["verdict"], "Burnt");
    assert!(l2_out["lean_code"].is_null());
    assert!(
        l2_out["report"]["attack_witnesses"]
            .as_array()
            .is_some_and(|ws| !ws.is_empty()),
        "expected concrete Stage 2 attack witness in bake_l2 report: {l2_out}"
    );

    let rust_out: serde_json::Value =
        serde_json::from_str(&bake_and_certify_rust(broken_cipher, false)).expect("valid JSON");
    assert_eq!(rust_out["ok"], false);
    assert_eq!(rust_out["verdict"], "Burnt");
    assert_eq!(rust_out["certified_rust"], false);
}

#[test]
fn s17_a_05_bake_l2_and_certify_rust_fail_closed_on_underbaked_and_burnt_weak() {
    // L2 theorem claiming 128-bit target with a weak 32-bit bound / underbaked reduction.
    let broken_thm = r#"
level L3
theorem broken_admit
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by admit("missing")
"#;
    let l2_out: serde_json::Value =
        serde_json::from_str(&bake_l2(broken_thm, 128.0, false)).expect("valid JSON");
    assert_eq!(
        l2_out["ok"], false,
        "bake_l2 must return ok: false on L3 admit (Underbaked/Burnt): {l2_out}"
    );
    assert!(l2_out["lean_code"].is_null());
    assert_ne!(l2_out["verdict"], "Proofed");
    assert_ne!(l2_out["verdict"], "Baked");

    let rust_out: serde_json::Value =
        serde_json::from_str(&bake_and_certify_rust(broken_thm, false)).expect("valid JSON");
    assert_eq!(rust_out["ok"], false);
    assert_eq!(rust_out["certified_rust"], false);
}

#[test]
fn rt_wasm_01_non_bake_entrypoints_return_ok_false_on_stage1_errors() {
    let stage1_err = "@correctness(1.5)\nscheme S is SymEnc:\n  fn enc(k: Bits[128], m: Bits[128]) -> Bits[128]:\n    return m\n";
    for (name, raw) in [
        ("attack", attack(stage1_err)),
        ("estimate", estimate(stage1_err, 128.0, false)),
        ("cook_latex", cook_latex(stage1_err, "cryptocode")),
        ("trace_equiv", trace_equiv(stage1_err)),
    ] {
        let v: serde_json::Value = serde_json::from_str(&raw).expect("valid JSON");
        assert_eq!(
            v["ok"], false,
            "wasm entrypoint `{name}` must return ok: false on Stage 1 error: {v}"
        );
    }

    let inconclusive_src = "level L2\nfn f(a: Int, k: Int) -> Int:\n  return a ^ k\n";
    let inc: serde_json::Value =
        serde_json::from_str(&attack(inconclusive_src)).expect("valid JSON");
    assert_eq!(
        inc["ok"], false,
        "wasm `attack` must return ok: false on W_ATTACK_INCONCLUSIVE: {inc}"
    );
    assert_eq!(inc["verdict"], "Underbaked");
}

#[test]
fn hw_w2_wasm_l3_zero_certs_and_estimate_below_target_fail_closed() {
    // L3 file with zero theorems/certificates must fail closed (never ok: true, Proofed).
    let l3_no_certs = "level L3\nfn id(x: Bits(128)) -> Bits(128):\n  return x\n";
    let res: serde_json::Value =
        serde_json::from_str(&bake_and_certify_rust(l3_no_certs, false)).expect("valid JSON");
    assert_eq!(res["ok"], false, "L3 with 0 certs must fail closed: {res}");
    assert_eq!(res["verdict"], "Underbaked", "L3 with 0 certs must be Underbaked: {res}");
    assert_eq!(res["certified_rust"], false);
    assert_eq!(res["cert_results"].as_array().unwrap().len(), 0);

    // Estimate returning below-target concrete bits must report ok: false.
    let weak_src = r#"
level L2
module WeakEst(secparam lambda = 64):
  game G0:
    return 0
  game G1:
    return 1
  theorem weak_thm
    claim: G0 ~= G1
    bound: 1 / 2^64
  proof:
    G0 ~> G1 by stat_tvd | loss: 1 / 2^64
  refine weak_thm:
    target: classical 128 bits
"#;
    let est: serde_json::Value =
        serde_json::from_str(&estimate(weak_src, 128.0, false)).expect("valid JSON");
    assert_eq!(est["ok"], false, "estimate below target must return ok: false: {est}");
}

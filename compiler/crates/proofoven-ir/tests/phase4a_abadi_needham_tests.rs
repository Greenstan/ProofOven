use proofoven_ir::{
    lookup_primitive, lower_and_check, DiagnosticEnvelope, OvenVerdict, PrimitiveStatus, Severity,
};

fn codes(diags: &[DiagnosticEnvelope]) -> Vec<&str> {
    diags.iter().map(|d| d.code.as_str()).collect()
}

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|e| panic!("failed to parse:\n{src}\nerr: {e:?}"));
    lower_and_check(ast).diagnostics
}

// ---------------------------------------------------------------------------
// Test 1: Principle 5 — Unauthenticated AES_CTR emits W_AN_ENC_WITHOUT_MAC;
//         switching to AES_GCM or adding HMAC_SHA256 clears it.
// ---------------------------------------------------------------------------

#[test]
fn test1_enc_without_mac_and_fixes() {
    let bad_ctr = r#"
protocol UnauthStream:
  round 1:
    A:
      iv <-$ Bits(128)
      ct = AES_CTR.encrypt(key = k, iv = iv, data = msg)
    A -> B: (iv, ct)
    B:
      pt = AES_CTR.decrypt(key = k, iv = iv, data = ct)
      output pt
"#;
    let diags = check_src(bad_ctr);
    let w = diags
        .iter()
        .find(|d| d.code == "W_AN_ENC_WITHOUT_MAC")
        .unwrap_or_else(|| panic!("expected W_AN_ENC_WITHOUT_MAC, got: {diags:?}"));
    assert_eq!(w.severity, Severity::Warning);
    assert_eq!(w.verdict_impact, OvenVerdict::NoClaims);
    assert!(
        w.repair_recipe
            .iter()
            .any(|r| r.contains("AES_GCM") && r.contains("HMAC_SHA256")),
        "expected AEAD / Encrypt-then-MAC repair hint, got: {:?}",
        w.repair_recipe
    );

    // Fix A: Switch to AES_GCM (AEAD)
    let good_gcm = r#"
protocol AuthStreamGcm:
  round 1:
    A:
      iv <-$ Bits(96)
      ct = AES_GCM.encrypt(k, iv, "", msg)
    A -> B: (iv, ct)
    B:
      pt = AES_GCM.decrypt(k, iv, "", ct, "")
      output pt
"#;
    let diags_gcm = check_src(good_gcm);
    assert!(
        !codes(&diags_gcm).contains(&"W_AN_ENC_WITHOUT_MAC"),
        "AES_GCM should clear W_AN_ENC_WITHOUT_MAC, got: {diags_gcm:?}"
    );
    assert!(
        diags_gcm.is_empty(),
        "clean AES_GCM data channel should have zero warnings, got: {diags_gcm:?}"
    );

    // Fix B: Add companion HMAC_SHA256 (Encrypt-then-MAC)
    let good_etm = r#"
protocol AuthStreamEtM:
  round 1:
    A:
      iv <-$ Bits(128)
      ct = AES_CTR.encrypt(key = k_enc, iv = iv, data = msg)
      tag = HMAC_SHA256(k_mac, (iv, ct))
    A -> B: (iv, ct, tag)
    B:
      verify tag == HMAC_SHA256(k_mac, (iv, ct)) else abort("bad_mac")
      pt = AES_CTR.decrypt(key = k_enc, iv = iv, data = ct)
      output pt
"#;
    let diags_etm = check_src(good_etm);
    assert!(
        !codes(&diags_etm).contains(&"W_AN_ENC_WITHOUT_MAC"),
        "Encrypt-then-MAC with HMAC_SHA256 should clear W_AN_ENC_WITHOUT_MAC, got: {diags_etm:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 2: Principle 4 — Symmetric Needham-Schroeder (1978) draft without
//         timestamp/freshness on k_ab emits W_AN_MISSING_FRESHNESS
//         (Denning-Sacco hazard); adding timestamp `ts` clears it.
// ---------------------------------------------------------------------------

#[test]
fn test2_needham_schroeder_78_denning_sacco_freshness() {
    let ns78 = r#"
protocol NeedhamSchroeder78:
  round 1:
    A:
      n_a <-$ Bits(128)
    A -> S: (A, B, n_a)
  round 2:
    S:
      k_ab <-$ Bits(128)
      ticket_b = Enc(k_bs, (k_ab, A))
      m2 = Enc(k_as, (n_a, B, k_ab, ticket_b))
    S -> A: m2
  round 3:
    A -> B: ticket_b
"#;
    let diags = check_src(ns78);
    let w = diags
        .iter()
        .find(|d| d.code == "W_AN_MISSING_FRESHNESS")
        .unwrap_or_else(|| panic!("expected W_AN_MISSING_FRESHNESS on NS78, got: {diags:?}"));
    assert_eq!(w.severity, Severity::Warning);
    assert!(
        w.repair_recipe
            .iter()
            .any(|r| r.contains("Denning") || r.contains("timestamp")),
        "expected Denning-Sacco repair hint, got: {:?}",
        w.repair_recipe
    );
    // NS78 includes explicit party identities A and B in both tickets, so no W_AN_MISSING_IDENTITY
    assert!(
        !codes(&diags).contains(&"W_AN_MISSING_IDENTITY"),
        "NS78 binds A and B explicitly; unexpected W_AN_MISSING_IDENTITY in: {diags:?}"
    );

    // Denning-Sacco (1981) fix: bind timestamp `ts` with `k_ab` in ticket_b
    let denning_sacco_fix = r#"
protocol DenningSacco81:
  round 1:
    A:
      n_a <-$ Bits(128)
    A -> S: (A, B, n_a)
  round 2:
    S:
      k_ab <-$ Bits(128)
      ticket_b = Enc(k_bs, (k_ab, A, ts))
      m2 = Enc(k_as, (n_a, B, k_ab, ts, ticket_b))
    S -> A: m2
  round 3:
    A -> B: ticket_b
"#;
    let diags_fixed = check_src(denning_sacco_fix);
    assert!(
        !codes(&diags_fixed).contains(&"W_AN_MISSING_FRESHNESS"),
        "adding timestamp `ts` should clear W_AN_MISSING_FRESHNESS, got: {diags_fixed:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 3: Principle 1 & 3 — Key-exchange message encrypting `(nonce, k_ab)`
//         without responder identity emits W_AN_MISSING_IDENTITY;
//         including `(B, nonce, k_ab)` clears it.
// ---------------------------------------------------------------------------

#[test]
fn test3_missing_identity_in_kex_and_fix() {
    let missing_id = r#"
protocol KexMissingId:
  round 1:
    A:
      nonce <-$ Bits(128)
      k_ab <-$ Bits(128)
      msg = Enc(k_as, (nonce, k_ab))
    A -> B: msg
"#;
    let diags = check_src(missing_id);
    let w = diags
        .iter()
        .find(|d| d.code == "W_AN_MISSING_IDENTITY")
        .unwrap_or_else(|| panic!("expected W_AN_MISSING_IDENTITY, got: {diags:?}"));
    assert_eq!(w.severity, Severity::Warning);
    assert!(
        w.repair_recipe.iter().any(|r| r.contains("identit")),
        "expected identity binding repair hint, got: {:?}",
        w.repair_recipe
    );

    let with_id = r#"
protocol KexWithId:
  round 1:
    A:
      nonce <-$ Bits(128)
      k_ab <-$ Bits(128)
      msg = Enc(k_as, (B, nonce, k_ab))
    A -> B: msg
"#;
    let diags_ok = check_src(with_id);
    assert!(
        !codes(&diags_ok).contains(&"W_AN_MISSING_IDENTITY"),
        "including responder identity B should clear W_AN_MISSING_IDENTITY, got: {diags_ok:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 4: `@allow(abadi_needham)` cleanly suppresses Abadi-Needham warnings.
// ---------------------------------------------------------------------------

#[test]
fn test4_allow_abadi_needham_suppresses_warnings() {
    let suppressed_decl = r#"
@allow(abadi_needham)
protocol HistoricalDraft:
  round 1:
    A:
      nonce <-$ Bits(128)
      k_ab <-$ Bits(128)
      c1 = AES_CTR.encrypt(key = k_as, iv = nonce, data = (nonce, k_ab))
    A -> B: c1
  round 2:
    B:
      c2 = Enc(k_bs, (k_ab, A))
    B -> A: c2
"#;
    let diags = check_src(suppressed_decl);
    assert!(
        !diags.iter().any(|d| d.code.starts_with("W_AN_") || d.code == "W_CBCMAC_VARLEN"),
        "@allow(abadi_needham) must suppress all Abadi-Needham warnings, got: {diags:?}"
    );

    // File-level suppression also works
    let suppressed_file = r#"
@allow(abadi_needham)
level L1

protocol HistoricalDraft2:
  round 1:
    A:
      ct = AES_CTR.encrypt(key = k, iv = iv, data = msg)
    A -> B: ct
"#;
    let diags_file = check_src(suppressed_file);
    assert!(
        !diags_file.iter().any(|d| d.code.starts_with("W_AN_")),
        "file-level @allow(abadi_needham) must suppress W_AN_* warnings, got: {diags_file:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 5: Variable-length CBC_MAC emits W_CBCMAC_VARLEN.
// ---------------------------------------------------------------------------

#[test]
fn test5_cbcmac_varlen_warning_and_fixed_len_clearance() {
    let varlen_fn = r#"
@allow(legacy_primitive)
fn tag_varlen(k, msg):
  return CBC_MAC(k, msg)
"#;
    let diags = check_src(varlen_fn);
    let w = diags
        .iter()
        .find(|d| d.code == "W_CBCMAC_VARLEN")
        .unwrap_or_else(|| panic!("expected W_CBCMAC_VARLEN, got: {diags:?}"));
    assert_eq!(w.severity, Severity::Warning);
    assert!(
        w.repair_recipe
            .iter()
            .any(|r| r.contains("AES_CMAC") && r.contains("HMAC_SHA256")),
        "expected AES_CMAC / HMAC_SHA256 repair hint, got: {:?}",
        w.repair_recipe
    );

    // Enforcing a fixed-length domain check clears W_CBCMAC_VARLEN
    let fixed_len_fn = r#"
@allow(legacy_primitive)
fn tag_fixed(k, msg):
  verify len(msg) == 16 else abort("bad_len")
  return CBC_MAC(k, msg)
"#;
    let diags_fixed = check_src(fixed_len_fn);
    assert!(
        !codes(&diags_fixed).contains(&"W_CBCMAC_VARLEN"),
        "fixed-length domain check should clear W_CBCMAC_VARLEN, got: {diags_fixed:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 6: Clean flagship PSI-CA and Schnorr protocols emit ZERO false-positive
//         Abadi-Needham warnings!
// ---------------------------------------------------------------------------

#[test]
fn test6_flagship_psi_ca_and_schnorr_have_zero_false_positives() {
    let schnorr_src = r#"
protocol SchnorrID:
  round 1:
    P:
      r <-$ Z_q
      t = g^r
    P -> V: t
  round 2:
    V:
      c <-$ Z_q
    V -> P: c
  round 3:
    P:
      s = r + c * sk
    P -> V: s
    V:
      verify g^s == t * pk^c else abort("bad_schnorr")
      output true
"#;
    let diags_schnorr = check_src(schnorr_src);
    assert!(
        !diags_schnorr.iter().any(|d| d.code.starts_with("W_AN_") || d.code == "W_CBCMAC_VARLEN"),
        "Schnorr protocol must emit zero Abadi-Needham warnings, got: {diags_schnorr:?}"
    );

    let psi_ca_src = r#"
protocol PSI_CA
  threat: malicious static (1-of-2, PPT)
:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L:
      mask <-$ Z_q
      pi_L = ZKP.prove(mask)
    L -> S: (r, C_r, pi_L)
    S:
      verify r == last_round + 1 else abort("replay")
      verify ZKP.VerifyExp(pi_L) else abort("bad_zkp")
      acc = H(r, C_r)
      last_round = r
    L:
      output card_r
"#;
    let diags_psi = check_src(psi_ca_src);
    assert!(
        !diags_psi.iter().any(|d| d.code.starts_with("W_AN_") || d.code == "W_CBCMAC_VARLEN"),
        "PSI-CA protocol must emit zero Abadi-Needham warnings, got: {diags_psi:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 7: Phase 4 Stdlib PrimitiveInfo Metadata Sync
// ---------------------------------------------------------------------------

#[test]
fn test7_phase4_stdlib_primitive_metadata_sync() {
    // Modern AEAD, MAC, and confidentiality modes
    let aes_gcm = lookup_primitive("AES_GCM").expect("AES_GCM registered");
    assert_eq!(aes_gcm.status, PrimitiveStatus::Recommended);

    let chacha_poly = lookup_primitive("ChaCha20_Poly1305").expect("ChaCha20_Poly1305 registered");
    assert_eq!(chacha_poly.status, PrimitiveStatus::Recommended);
    assert!(chacha_poly.classical_bits.contains("256"));

    let cmac = lookup_primitive("AES_CMAC").expect("AES_CMAC registered");
    assert_eq!(cmac.status, PrimitiveStatus::Recommended);

    for mode in ["AES_CTR", "AES_CFB", "AES_OFB"] {
        let info = lookup_primitive(mode).unwrap_or_else(|| panic!("{mode} registered"));
        assert_eq!(info.status, PrimitiveStatus::Recommended);
        assert!(
            info.known_attacks.contains("MAC") || info.replacement.contains("MAC"),
            "{mode} metadata should note MAC/AEAD requirement"
        );
    }

    // Legacy CBC_MAC
    let cbcmac = lookup_primitive("CBC_MAC").expect("CBC_MAC registered");
    assert_eq!(cbcmac.status, PrimitiveStatus::Legacy);

    // Broken DoubleDES & RailFence
    let ddes = lookup_primitive("DoubleDES").expect("DoubleDES registered");
    assert_eq!(ddes.status, PrimitiveStatus::Broken);
    assert!(ddes.classical_bits.contains("57"));

    let rail = lookup_primitive("RailFence").expect("RailFence registered");
    assert_eq!(rail.status, PrimitiveStatus::Broken);

    // Modern / Textbook PKE & AHE (Q-Broken)
    for pke in ["Rabin", "GoldwasserMicali", "Paillier"] {
        let info = lookup_primitive(pke).unwrap_or_else(|| panic!("{pke} registered"));
        assert_eq!(info.status, PrimitiveStatus::Recommended);
        assert!(
            info.quantum_bits.contains("0 bits") && info.quantum_bits.contains("Shor"),
            "{pke} should be marked Q-Broken (Shor)"
        );
    }

    // Poseidon2, BLS12_381, and SigmaBullets are all concrete implementations (no longer mock).
    let pos2 = lookup_primitive("Poseidon2").expect("Poseidon2 registered");
    assert!(
        pos2.category.contains("Goldilocks") && !pos2.category.contains("Idealized"),
        "Poseidon2 should be updated to concrete Goldilocks algebraic Poseidon2, got: {}",
        pos2.category
    );
    let bls = lookup_primitive("BLS12_381").expect("BLS12_381 registered");
    assert!(!bls.category.contains("Idealized") && !bls.category.contains("Mock"));
    let sb = lookup_primitive("SigmaBullets").expect("SigmaBullets registered");
    assert!(!sb.category.contains("Idealized") && !sb.category.contains("Mock"));

    // DoubleDES and RailFence emit W_BROKEN_PRIMITIVE in protocols/functions
    let broken_src = r#"
fn demo(k, m):
  a = DoubleDES.encrypt(k, m)
  b = RailFence.encrypt(3, m)
  return (a, b)
"#;
    let diags = check_src(broken_src);
    let broken_msgs: Vec<&str> = diags
        .iter()
        .filter(|d| d.code == "W_BROKEN_PRIMITIVE")
        .map(|d| d.message.as_str())
        .collect();
    assert!(broken_msgs.iter().any(|m| m.contains("DoubleDES")));
    assert!(broken_msgs.iter().any(|m| m.contains("RailFence")));
}

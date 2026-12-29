use proofoven_ir::flow::ProgramFlowAnalysis;
use proofoven_ir::primitives::{
    lookup_primitive, lookup_primitive_meta, lookup_weak_or_broken_primitive,
};
use proofoven_ir::{all_primitives, lower_and_check, scan_legacy_primitives, PrimitiveKind};
use proofoven_syntax::parse;

fn check_codes(src: &str) -> Vec<String> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    lower_and_check(ast)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

fn parse_ast(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"))
}

#[test]
fn sc01_index_alias_and_import_forms_resolve_to_broken_primitive_ids() {
    let direct = parse_ast("level L1\nh = std.legacy[\"MD5\"]\n");
    let findings = scan_legacy_primitives(&direct);
    assert!(
        findings.iter().any(|f| f.primitive.name == "MD5"),
        "expected MD5 finding for indexed std.legacy[\"MD5\"], got: {findings:?}"
    );
    let ast = parse_ast("level L1\nh = std.legacy[\"MD5\"]\n");
    let diags = lower_and_check(ast).diagnostics;
    assert!(
        diags.iter().any(|d| d.code == "W_BROKEN_PRIMITIVE" && d.message.contains("MD5")),
        "expected W_BROKEN_PRIMITIVE for indexed MD5, got: {diags:?}"
    );

    for src in [
        "level L1\nimport std as S\nh = S.legacy[\"MD5\"]\n",
        "level L1\nimport std.legacy as L\nh = L[\"MD5\"]\n",
        "level L1\nimport std.legacy.MD5 as H\nh = H(\"abc\")\n",
    ] {
        let ast = parse_ast(src);
        let findings = scan_legacy_primitives(&ast);
        assert!(
            findings.iter().any(|f| f.primitive.name == "MD5"),
            "expected MD5 finding for import/alias form:\n{src}\nfindings: {findings:?}"
        );
        let diags = lower_and_check(parse_ast(src)).diagnostics;
        assert!(
            diags
                .iter()
                .any(|d| d.code == "W_BROKEN_PRIMITIVE" || d.code == "W_LEGACY_PRIMITIVE"),
            "expected broken primitive diagnostic for:\n{src}\ngot: {diags:?}"
        );
    }

    // Dynamic key into the broken legacy namespace is rejected fail-closed.
    let dyn_src = "level L1\nk = \"MD5\"\nh = std.legacy[k]\n";
    let diags = lower_and_check(parse_ast(dyn_src)).diagnostics;
    assert!(
        diags.iter().any(|d| d.code == "W_BROKEN_PRIMITIVE" && d.message.contains("dynamic")),
        "expected fail-closed diagnostic for dynamic std.legacy key, got: {diags:?}"
    );
}

#[test]
fn sc02_dead_aead_identifier_does_not_downgrade_hash_or_silence_an_warning() {
    let src = r#"
protocol Sender:
  round 1:
    P: c = AES_CTR.encrypt(key = Hex("00"), iv = Hex("00"), data = Hex("ff"))
       K = AES_GCM
    P -> V: c
"#;
    assert!(
        check_codes(src).contains(&"W_AN_ENC_WITHOUT_MAC".to_string()),
        "dead AES_GCM identifier must not silence W_AN_ENC_WITHOUT_MAC"
    );

    let real_gcm = r#"
protocol Auth:
  round 1:
    P: iv <-$ Bits(96)
       c = AES_GCM.encrypt(k, iv, aad, msg)
    P -> V: c
"#;
    assert!(
        !check_codes(real_gcm).contains(&"W_AN_ENC_WITHOUT_MAC".to_string()),
        "a real resolved AES_GCM call must clear W_AN_ENC_WITHOUT_MAC"
    );
}

#[test]
fn sc03_helper_function_findings_carry_declaration_tag() {
    let src = r#"
fn fingerprint(x: Bytes) -> Bytes:
  return std.legacy.MD5(x)

protocol P:
  round 1:
    A: H = fingerprint("msg")
    A -> B: H
"#;
    let findings = scan_legacy_primitives(&parse_ast(src));
    let f = findings
        .iter()
        .find(|f| f.primitive.name == "MD5")
        .expect("expected MD5 finding in helper fn");
    assert_eq!(f.in_function.as_deref(), Some("fingerprint"));
}

#[test]
fn sc04_flow_summary_checks_randomness_and_nonce_flow_not_names() {
    let src = r#"
level L1
scheme DetNonce is SymEnc:
  encrypt(k: Byte[16], nonce: Byte[12], m: Bytes) -> Bytes:
    dummy = nonce[0..0]
    return xor_bytes(m, k)
  decrypt(k: Byte[16], nonce: Byte[12], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k)

scheme SampledDet is SymEnc:
  encrypt(k: Byte[16], m: Bytes) -> Bytes:
    r <-$ uniform(Byte[16])
    return xor_bytes(m, k)
  decrypt(k: Byte[16], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k)

scheme RandomizedGood is SymEnc:
  encrypt(k: Byte[16], nonce: Byte[12], m: Bytes) -> Bytes:
    return xor_bytes(m, k || nonce)
  decrypt(k: Byte[16], nonce: Byte[12], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k || nonce)

scheme AEADNonceGood is SymEnc:
  encrypt(k: Byte[16], nonce: Byte[12], aad: Bytes, m: Bytes) -> Bytes:
    return AES_GCM.encrypt(k, nonce, aad, m)
  decrypt(k: Byte[16], nonce: Byte[12], aad: Bytes, ct: Bytes, tag: Bytes) -> Bytes:
    return AES_GCM.decrypt(k, nonce, aad, ct, tag)
"#;
    let ast = parse_ast(src);
    let res = lower_and_check(ast.clone());
    let det_warn = |name: &str| {
        res.ir
            .schemes
            .iter()
            .find(|s| s.name == name)
            .unwrap_or_else(|| panic!("scheme {name} missing"))
            .body_warnings
            .iter()
            .any(|w| w.code == "W_SCHEME_DETERMINISTIC_ENCRYPT")
    };
    assert!(det_warn("DetNonce"), "unused nonce parameter must not suppress warning");
    assert!(det_warn("SampledDet"), "unused sampled randomness must not suppress warning");
    assert!(!det_warn("RandomizedGood"), "nonce flowing into ciphertext clears warning");
    assert!(!det_warn("AEADNonceGood"), "nonce flowing into AES_GCM clears warning");

    let flow = ProgramFlowAnalysis::new(&ast);
    let det = flow.method_summary("DetNonce", "encrypt").expect("DetNonce encrypt summary");
    assert!(!det.output_is_random);
    assert!(!det.param("nonce").unwrap().flows_to_output);
    assert!(
        flow.summary_for("OTP.encrypt").is_some(),
        "self-hosted stdlib scheme methods must be included in the flow summaries"
    );
}

#[test]
fn sc05_alias_resolver_metadata_and_processor_bits_are_honest() {
    for alias in ["TDES", "DES3", "AES_CBC", "SHA-1"] {
        assert!(
            lookup_weak_or_broken_primitive(alias).is_some(),
            "common alias resolver must flag broken/legacy alias {alias}"
        );
    }
    let gcm = lookup_primitive("AES_GCM").expect("AES_GCM registered");
    assert!(!gcm.constant_time, "AES_GCM GHASH table lookups are not constant-time");
    assert_eq!(gcm.signature.key_bits, 128);
    assert!(gcm.classical_bits.contains("128"));
    assert!(!gcm.classical_bits.contains("256"));

    let aes256 = lookup_primitive("AES256").expect("AES256 registered");
    assert!(aes256.runtime_backed);
    assert_eq!(aes256.kind, PrimitiveKind::BlockCipher);
    assert!(lookup_primitive_meta("AES256").is_some());

    // No non-runtime catalog entry may masquerade as a live runtime primitive.
    for p in all_primitives() {
        if p.name == "AES256" {
            assert!(p.runtime_backed);
        }
    }
}

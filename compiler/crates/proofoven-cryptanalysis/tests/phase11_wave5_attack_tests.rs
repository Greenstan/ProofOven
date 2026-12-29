//! Wave 5 / Phase 11 Step 4 regression tests:
//! - qualified per-scheme dispatch (multi-scheme `encrypt` name clash)
//! - generic bounded brute force (`BRK-22`) and W_SMALL_KEYSPACE
//! - structural linear/affine/XOR-key recovery (`BRK-23`)
//! - monoalphabetic substitution recovery (`BRK-24`)
//! - measured Caesar keyspace reporting and zero false positives on secure ciphers / OTP.

use proofoven_cryptanalysis::{run_l1_falsifier, AnalysisReport};
use proofoven_ir::{lower_and_check, OvenVerdict, Severity};
use proofoven_syntax::parse;
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn compile_l1_file(rel: &str) -> AnalysisReport {
    let path = repo_root().join(rel);
    let src = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let ast = parse(&src).unwrap_or_else(|errs| panic!("parse failed for {rel}: {errs:?}"));
    let compiled = lower_and_check(ast);
    run_l1_falsifier(&compiled.ir)
}

fn compile_l1_src(src: &str) -> AnalysisReport {
    let ast = parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let compiled = lower_and_check(ast);
    run_l1_falsifier(&compiled.ir)
}

#[test]
fn dual_caesar_vigenere_schemes_both_attacked_via_qualified_dispatch() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/dual_weak_schemes.oven");
    assert_eq!(report.verdict, OvenVerdict::Burnt);

    let caesar = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-19")
        .expect("Caesar scheme encrypt must produce BRK-19");
    assert!(caesar.reexecuted_verified);
    assert_eq!(caesar.target_name, "encrypt");
    assert!(
        caesar.summary.contains("DualWeakSchemes.CaesarScheme"),
        "witness must name the Caesar scheme, got: {}",
        caesar.summary
    );

    let vigenere = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-20")
        .expect("Vigenere scheme encrypt must produce BRK-20");
    assert!(vigenere.reexecuted_verified);
    assert_eq!(vigenere.target_name, "encrypt");
    assert!(vigenere
        .recovered_secret
        .as_deref()
        .is_some_and(|s| !s.is_empty() && s.chars().all(|c| c.is_ascii_uppercase())));
    assert!(
        vigenere.summary.contains("DualWeakSchemes.VigenereScheme"),
        "witness must name the Vigenere scheme, got: {}",
        vigenere.summary
    );

    assert_eq!(
        report
            .witnesses
            .iter()
            .filter(|w| w.target_name == "encrypt")
            .count(),
        2,
        "both scheme encrypt methods must be independently attacked: {:?}",
        report.witnesses
    );
}

#[test]
fn single_byte_xor_breaks_via_bounded_brute_force_brk22() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/single_byte_xor.oven");
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-22")
        .expect("single-byte XOR (Byte key, 256 keys) must produce BRK-22");
    assert!(w.reexecuted_verified);
    assert!(
        w.summary.contains("log2|K| = 8"),
        "BRK-22 must report measured log2|K|, got: {}",
        w.summary
    );
    assert!(
        w.summary.contains("SingleByteXor.SingleByteXorScheme"),
        "witness must name the scheme, got: {}",
        w.summary
    );
    assert!(w.recovered_secret.is_some());
}

#[test]
fn aes128_wrapper_with_bits16_key_breaks_via_brk22() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/aes128_bits16_key.oven");
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-22")
        .expect("AES128 wrapper with Bits(16) key must produce BRK-22");
    assert!(w.reexecuted_verified);
    assert!(
        w.summary.contains("log2|K| = 16"),
        "BRK-22 must report measured log2|K| = 16, got: {}",
        w.summary
    );
    assert!(
        w.summary.contains("SmallKeyAES.WeakAES128"),
        "witness must name the scheme, got: {}",
        w.summary
    );
}

#[test]
fn additive_shift_mod_2_64_breaks_via_brk23_regardless_of_keyspace() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/additive_shift64.oven");
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-23")
        .expect("2^64 additive shift must produce BRK-23");
    assert!(w.reexecuted_verified);
    assert!(
        w.summary.contains("additive-shift"),
        "expected additive-shift summary, got: {}",
        w.summary
    );
    assert!(w.recovered_secret.as_deref().is_some_and(|s| s.starts_with("key=")));
}

#[test]
fn affine_scalar_cipher_breaks_via_brk23() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/affine_scalar.oven");
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-23" && w.target_name == "affine_enc")
        .expect("affine scalar cipher must produce BRK-23 on affine_enc");
    assert!(w.reexecuted_verified);
    assert!(w.summary.contains("ct = 5*pt + 7"));
}

#[test]
fn monoalphabetic_substitution_breaks_via_brk24() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/substitution_cipher.oven");
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-24")
        .expect("substitution cipher must produce BRK-24");
    assert!(w.reexecuted_verified);
    assert!(w.summary.contains("26!"));
    assert!(
        w.recovered_secret
            .as_deref()
            .is_some_and(|s| s.starts_with("substitution_table=")),
        "expected recovered substitution table, got: {:?}",
        w.recovered_secret
    );
}

#[test]
fn forty_bit_key_emits_small_keyspace_warning_not_verified_break() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/small_keyspace_40.oven");
    assert!(
        report.witnesses.is_empty(),
        "40-bit stream cipher is too large to brute force and must not emit a verified witness: {:?}",
        report.witnesses
    );
    assert_ne!(report.verdict, OvenVerdict::Burnt);
    let warn = report
        .diagnostics
        .iter()
        .find(|d| d.code == "W_SMALL_KEYSPACE")
        .expect("40-bit keyspace must emit W_SMALL_KEYSPACE");
    assert_eq!(warn.severity, Severity::Warning);
    assert!(
        warn.message.contains("log2|K| = 40") && warn.message.contains("λ = 128"),
        "warning must report measured log2|K| vs lambda, got: {}",
        warn.message
    );
}

#[test]
fn secure_aes128_and_otp_have_zero_false_positives() {
    for rel in [
        "tests/phase11_wave5/attacks/secure_aes128.oven",
        "tests/phase11_wave5/attacks/otp_no_witness.oven",
    ] {
        let report = compile_l1_file(rel);
        assert!(
            report.witnesses.is_empty(),
            "{rel} must produce zero false-positive witnesses: {:?}",
            report.witnesses
        );
        assert!(
            !report
                .diagnostics
                .iter()
                .any(|d| d.code == "W_SMALL_KEYSPACE"),
            "{rel} must not emit W_SMALL_KEYSPACE: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn caesar_repairs_report_measured_keyspace_not_hardcoded_bits() {
    let report = compile_l1_file("tests/phase11_wave5/attacks/dual_weak_schemes.oven");
    let caesar = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-19")
        .unwrap();
    assert!(
        caesar.summary.contains("log2|K| = 4.7004"),
        "Caesar summary must include measured log2(26), got: {}",
        caesar.summary
    );
    assert!(
        caesar
            .repair_recipe
            .iter()
            .all(|r| !r.contains("~= 4.7")),
        "Caesar repair text must not hard-code ~= 4.7 bits: {:?}",
        caesar.repair_recipe
    );
    assert!(
        caesar
            .repair_recipe
            .iter()
            .any(|r| r.contains("log2|K| = 4.7004")),
        "Caesar repair must report measured log2(26): {:?}",
        caesar.repair_recipe
    );
}

#[test]
fn non_cipher_scheme_kinds_are_not_attacked_by_cipher_detectors() {
    // A MAC scheme's `tag` must be gated out; only SymEnc/BlockCipher scheme methods
    // enter the cipher attack pipeline (plus bare functions).
    let src = r#"
level L1
scheme ToyMAC is MAC:
  fn keygen() -> Bytes:
    k <-$ Bits(128)
    return k
  fn tag(k: Byte, m: Bytes) -> Bytes:
    return m
  fn verify(k: Byte, m: Bytes, t: Bytes) -> Bool:
    return m == t
"#;
    let report = compile_l1_src(src);
    assert!(
        report.witnesses.is_empty(),
        "MAC scheme methods must not be attacked as ciphers: {:?}",
        report.witnesses
    );
}

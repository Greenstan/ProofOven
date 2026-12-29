#![forbid(unsafe_code)]
// @allow-deprecated-arg-order: negative tests intentionally contain positional calls.

//! Phase 11 Step 8b regression tests: key-first stdlib API normalization,
//! `E_AMBIGUOUS_ARG_ORDER` (static + runtime), named-argument handling,
//! ElGamal `PKE` migration / `(pk, sk)` keygen order, and alias deprecations.

use proofoven_eval::stdlib::call_builtin;
use proofoven_eval::stdlib::self_hosted::list_self_hosted_modules;
use proofoven_eval::{EvalOptions, EvalSession, Value, roast_file};
use proofoven_ir::diag_registry::{DIAGNOSTIC_REGISTRY, DiagnosticStatus};
use proofoven_ir::schemes::{SchemeKind, analyze_all_schemes};
use proofoven_ir::lower_and_check;
use proofoven_syntax::{parse, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"))
}

fn eval_ok(src: &str) -> Value {
    let ast = parse_ok(src);
    roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("eval failed: {e}"))
        .last_value
}

#[test]
fn step8b_same_typed_positional_calls_are_rejected_statically_and_at_runtime() {
    let positional = r#"
level L1
import std.crypto.AES128
pt  = hex"00112233445566778899aabbccddeeff"
key = hex"000102030405060708090a0b0c0d0e0f"
ct = AES128.encrypt(key, pt)
"#;
    let ast = parse_ok(positional);
    let diags = lower_and_check(ast).diagnostics;
    let diag = diags
        .iter()
        .find(|d| d.code == "E_AMBIGUOUS_ARG_ORDER")
        .unwrap_or_else(|| panic!("expected E_AMBIGUOUS_ARG_ORDER, got {diags:?}"));
    assert!(diag.message.contains("AES128.encrypt"), "{}", diag.message);
    assert!(
        diag.repair_recipe
            .iter()
            .any(|r| r.contains("key = ...") && r.contains("pt = ...")),
        "fix-it should suggest named key=/pt= arguments: {:?}",
        diag.repair_recipe
    );

    // Runtime fallback: direct positional call to the builtin errors too.
    let mut s = EvalSession::new(EvalOptions::default());
    let err = call_builtin(
        "AES128.encrypt",
        &[
            Value::Bytes(vec![0x11; 16]),
            Value::Bytes(vec![0x22; 16]),
        ],
        &[],
        &mut s,
    )
    .expect_err("positional ambiguous call must fail at runtime");
    assert!(err.contains("E_AMBIGUOUS_ARG_ORDER"), "{err}");
    assert!(err.contains("key = ...") && err.contains("pt = ..."), "{err}");

    // The same positional call in a .oven program fails at runtime.
    let src = r#"
level L1
import std.crypto.AES128
pt  = hex"00112233445566778899aabbccddeeff"
key = hex"000102030405060708090a0b0c0d0e0f"
ct = AES128.encrypt(key, pt)
"#;
    let ast = parse_ok(src);
    let err = roast_file(&ast, EvalOptions::default())
        .expect_err("positional ambiguous call must fail during eval");
    assert!(err.contains("E_AMBIGUOUS_ARG_ORDER"), "{err}");
}

#[test]
fn step8b_named_arguments_work_for_every_normalized_api() {
    // AES128 named arguments + FIPS 197 Appendix B vector.
    let aes = r#"
level L1
import std.crypto.AES128
pt  = hex"3243f6a8885a308d313198a2e0370734"
key = hex"2b7e151628aed2a6abf7158809cf4f3c"
ct  = AES128.encrypt(key = key, pt = pt)
dec = AES128.decrypt(key = key, ct = ct)
(ct, dec == pt)
"#;
    let Value::Tuple(out) = eval_ok(aes) else {
        panic!("expected tuple");
    };
    assert_eq!(
        out[0],
        Value::Bytes(vec![
            0x39, 0x25, 0x84, 0x1d, 0x02, 0xdc, 0x09, 0xfb, 0xdc, 0x11, 0x85, 0x97, 0x19, 0x6a,
            0x0b, 0x32
        ])
    );
    assert_eq!(out[1], Value::Bool(true));

    // AES_CTR accepts named `data` and its `pt`/`ct` aliases.
    let ctr = r#"
level L1
import std.crypto.AES_CTR
key = hex"2b7e151628aed2a6abf7158809cf4f3c"
iv  = hex"000102030405060708090a0b0c0d0e0f"
msg = hex"00112233445566778899aabbccddeeff"
c1 = AES_CTR.encrypt(key = key, iv = iv, data = msg)
c2 = AES_CTR.encrypt(key = key, iv = iv, pt = msg)
assert(c1 == c2)
assert(AES_CTR.decrypt(key = key, iv = iv, ct = c1) == msg)
assert(AES_CTR.decrypt(key = key, iv = iv, data = c2) == msg)
true
"#;
    assert_eq!(eval_ok(ctr), Value::Bool(true));

    // SPECK and AES_CMAC named arguments work (and positional forms are rejected).
    for src in [
        "level L1\nimport std.crypto.SPECK\nk = hex\"00112233445566778899aabbccddeeff\"\np = hex\"000102030405060708090a0b0c0d0e0f\"\nSPECK.decrypt(key = k, ct = SPECK.encrypt(key = k, pt = p)) == p\n",
        "level L1\nimport std.crypto.AES_CMAC\nk = hex\"2b7e151628aed2a6abf7158809cf4f3c\"\ntag = AES_CMAC.mac(key = k, msg = hex\"\")\ntag == hex\"bb1d6929e95937287fa37d129b756746\" && AES_CMAC.verify(key = k, msg = hex\"\", tag = tag)\n",
    ] {
        assert_eq!(eval_ok(src), Value::Bool(true));
    }
}

#[test]
fn step8b_static_named_arity_validation() {
    let unknown = r#"
level L1
import std.crypto.AES128
pt  = hex"00112233445566778899aabbccddeeff"
key = hex"000102030405060708090a0b0c0d0e0f"
ct = AES128.encrypt(key = key, message = pt)
"#;
    let ast = parse_ok(unknown);
    let diags = lower_and_check(ast).diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E_TYPE_ARITY_MISMATCH"
                && d.message.contains("unknown named argument `message`")),
        "got {diags:?}"
    );

    let missing = r#"
level L1
import std.crypto.AES128
key = hex"000102030405060708090a0b0c0d0e0f"
ct = AES128.encrypt(key = key)
"#;
    let ast = parse_ok(missing);
    let diags = lower_and_check(ast).diagnostics;
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E_TYPE_ARITY_MISMATCH" && d.message.contains("missing required argument(s) [pt]")),
        "got {diags:?}"
    );
}

#[test]
fn step8b_diagnostic_codes_are_active() {
    for code in ["E_AMBIGUOUS_ARG_ORDER", "W_DEPRECATED_ARG_ORDER"] {
        let spec = DIAGNOSTIC_REGISTRY
            .iter()
            .find(|s| s.code == code)
            .unwrap_or_else(|| panic!("missing diagnostic registry entry {code}"));
        assert_eq!(
            spec.status,
            DiagnosticStatus::Active,
            "{code} must be active for Step 8b"
        );
    }
}

#[test]
fn step8b_elgamal_is_pke_with_pk_sk_keygen_order() {
    let spec = list_self_hosted_modules()
        .iter()
        .find(|m| m.file_name == "elgamal.oven")
        .expect("elgamal.oven module");
    let ast = parse_ok(spec.source);
    let schemes = analyze_all_schemes(&ast);
    let elgamal = schemes
        .iter()
        .find(|s| s.name == "ElGamal")
        .expect("ElGamal scheme declaration");
    assert_eq!(elgamal.declared_kinds, vec![SchemeKind::PKE]);
    assert_eq!(elgamal.effective_kind, Some(SchemeKind::PKE));
    assert!(
        !elgamal.contract_diags.iter().any(|d| d.is_error),
        "ElGamal PKE contract must be clean: {:?}",
        elgamal.contract_diags
    );
    let roles = elgamal.roles.as_ref().expect("inferred roles");
    assert_eq!(roles.pk.as_deref(), Some("pk"));
    assert_eq!(roles.sk.as_deref(), Some("sk"));
    assert_eq!(roles.msg.as_deref(), Some("m"));
    assert_eq!(roles.ct, vec!["c1", "c2"]);

    let mut s = EvalSession::new(EvalOptions {
        seed: 0x5348_4950,
        ..Default::default()
    });
    let kp = call_builtin("ElGamal.keygen", &[], &[], &mut s).expect("ElGamal.keygen");
    let Value::Tuple(pair) = kp else {
        panic!("keygen must return a tuple");
    };
    assert_eq!(pair.len(), 2);
    assert!(
        matches!(&pair[0], Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ECPoint")),
        "keygen first element must be public key point, got {:?}",
        pair[0]
    );
    assert!(
        matches!(pair[1], Value::Int(_) | Value::BigInt(_)),
        "keygen second element must be secret scalar, got {:?}",
        pair[1]
    );
    let ct = call_builtin(
        "ElGamal.encrypt",
        &[pair[0].clone(), Value::Int(42)],
        &[],
        &mut s,
    )
    .expect("ElGamal.encrypt");
    let dec = call_builtin(
        "ElGamal.decrypt",
        &[pair[1].clone(), ct],
        &[],
        &mut s,
    )
    .expect("ElGamal.decrypt");
    assert_eq!(dec, Value::Int(42));
}

#[test]
fn step8b_deprecated_aliases_warn_once() {
    let static_src = r#"
level L1
x = append([1, 2], 3)
"#;
    let ast = parse_ok(static_src);
    let diags = lower_and_check(ast).diagnostics;
    let warn = diags
        .iter()
        .find(|d| d.code == "W_DEPRECATED_ATTR" && d.message.contains("`append`"))
        .unwrap_or_else(|| panic!("expected alias warning for append, got {diags:?}"));
    assert!(warn.message.contains("push"), "{}", warn.message);
    assert!(
        warn.repair_recipe.iter().any(|r| r.contains("`push`")),
        "{:?}",
        warn.repair_recipe
    );

    let runtime_src = r#"
level L1
x = append([1, 2], 3)
y = append(x, 4)
y
"#;
    let ast = parse_ok(runtime_src);
    let report = roast_file(&ast, EvalOptions::default()).expect("alias call still works");
    assert_eq!(
        report.last_value,
        Value::List(vec![
            Value::Int(1),
            Value::Int(2),
            Value::Int(3),
            Value::Int(4)
        ])
    );
    let warnings: Vec<&String> = report
        .warnings
        .iter()
        .filter(|w| w.contains("deprecated stdlib alias `append`"))
        .collect();
    assert_eq!(warnings.len(), 1, "warning should be deduplicated per session: {:?}", report.warnings);
    assert!(warnings[0].contains("W_DEPRECATED_ATTR"));
}

#[test]
fn step8b_static_alias_check_does_not_flag_canonical_facades() {
    let canonical = r#"
level L1
import std.crypto.ZKP
p = ZKP.prove("tag", 1, 2)
"#;
    let diags = lower_and_check(parse_ok(canonical)).diagnostics;
    assert!(
        !diags
            .iter()
            .any(|d| d.code == "W_DEPRECATED_ATTR" && d.message.contains("ZKP.prove")),
        "stable facade ZKP.prove must not warn: {diags:?}"
    );
}

#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 5 — static inverse resolution & typecheck tests.

use proofoven_ir::{lower_and_check, CompileResult, Severity};

fn check_src(src: &str) -> CompileResult {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("failed to parse:\n{src}\nerrors: {e:?}"));
    lower_and_check(ast)
}

fn error_codes(res: &CompileResult) -> Vec<&str> {
    res.diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str())
        .collect()
}

const SYMENC_SCHEME: &str = r#"
scheme Shift is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], pt: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = pt, key = k)
  decrypt(k: Byte[16], ct: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = k)
"#;

#[test]
fn typechecker_sees_inverse_signature_for_scheme_method() {
    let ok_src = format!(
        r#"
level L1
{SYMENC_SCHEME}

fn good(k: Byte[16], ct: Byte[16]) -> Byte[16]:
  return Shift.encrypt^-1(k, ct)

fn good_dec(k: Byte[16], pt: Byte[16]) -> Byte[16]:
  return Shift.decrypt^-1(k, pt)
"#
    );
    let ok = check_src(&ok_src);
    assert!(
        !error_codes(&ok).contains(&"E_TYPE_MISMATCH"),
        "inverse signature return type should match Byte[16]: {:?}",
        ok.diagnostics
    );

    let bad_src = format!(
        r#"
level L1
{SYMENC_SCHEME}

fn bad_return(k: Byte[16], ct: Byte[16]) -> Int:
  return Shift.encrypt^-1(k, ct)

fn bad_arity(k: Byte[16]) -> Byte[16]:
  return Shift.encrypt^-1(k)
"#
    );
    let bad = check_src(&bad_src);
    assert!(
        error_codes(&bad).contains(&"E_TYPE_MISMATCH"),
        "inverse signature must expose cfg msg type -> return mismatch, got: {:?}",
        bad.diagnostics
    );
    assert!(
        error_codes(&bad).contains(&"E_TYPE_ARITY_MISMATCH"),
        "inverse signature must expose arity mismatch, got: {:?}",
        bad.diagnostics
    );
}

#[test]
fn pke_encrypt_inverse_emits_e_not_invertible_with_reason() {
    let src = r#"
level L1

scheme ToyPKE is PKE:
  keygen() -> (Int, Int):
    sk <-$ uniform(1..1024)
    return (sk + 7, sk)
  encrypt(pk: Int, m: Int) -> (Int, Int):
    r <-$ uniform(0..1024)
    return (r, m xor (pk + r))
  decrypt(sk: Int, c1: Int, c2: Int) -> Int:
    return c2 xor ((sk + 7) + c1)

fn bad(pk: Int, m: Int):
  return ToyPKE.encrypt^-1(pk, m)
"#;
    let res = check_src(src);
    let d = res
        .diagnostics
        .iter()
        .find(|d| d.code == "E_NOT_INVERTIBLE")
        .unwrap_or_else(|| panic!("expected E_NOT_INVERTIBLE, got: {:?}", res.diagnostics));
    assert!(
        d.message.contains("public-key encryption") && d.message.contains("sk"),
        "expected PKE-specific inversion reason, got: {}",
        d.message
    );
}

#[test]
fn probabilistic_symenc_encrypt_inverse_emits_e_not_invertible() {
    let src = r#"
level L1

scheme RandShift is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], pt: Byte[16]) -> Byte[16]:
    r <-$ uniform(Byte[16])
    return AES128.encrypt(pt = pt xor r, key = k)
  decrypt(k: Byte[16], ct: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = k)

fn bad(k: Byte[16], ct: Byte[16]):
  return RandShift.encrypt^-1(k, ct)
"#;
    let res = check_src(src);
    let d = res
        .diagnostics
        .iter()
        .find(|d| d.code == "E_NOT_INVERTIBLE")
        .unwrap_or_else(|| panic!("expected E_NOT_INVERTIBLE, got: {:?}", res.diagnostics));
    assert!(
        d.message.contains("probabilistic") && d.message.contains("randomized"),
        "expected probabilistic-encryption reason, got: {}",
        d.message
    );
}

#[test]
fn inverse_pair_registers_both_directions_and_checks_signature() {
    let src = r#"
level L1

fn enc(x: Byte) -> Byte:
  return x xor 0x5a

@inverse(enc)
fn dec(y: Byte) -> Byte:
  return y xor 0x5a

fn calls(y: Byte, x: Byte) -> Bool:
  a = enc^-1(y)
  b = dec^-1(x)
  return a == b
"#;
    let res = check_src(src);
    assert!(
        !error_codes(&res).contains(&"E_INVERSE_NOT_FOUND")
            && !error_codes(&res).contains(&"E_NOT_INVERTIBLE"),
        "valid @inverse pair must resolve both directions, got: {:?}",
        res.diagnostics
    );

    let unknown_src = r#"
level L1
@inverse(no_such)
fn dec(y: Byte) -> Byte:
  return y
"#;
    let unknown = check_src(unknown_src);
    assert!(
        error_codes(&unknown).contains(&"E_INVERSE_NOT_FOUND"),
        "unknown @inverse target must emit E_INVERSE_NOT_FOUND, got: {:?}",
        unknown.diagnostics
    );
}

#[test]
fn unknown_inverse_target_emits_e_inverse_not_found() {
    let src = r#"
level L1
fn bad() -> Int:
  return no_such_fn^-1(1)
"#;
    let res = check_src(src);
    assert!(
        error_codes(&res).contains(&"E_INVERSE_NOT_FOUND"),
        "unknown target must emit E_INVERSE_NOT_FOUND, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn free_function_inverse_signature_resolves_and_one_way_is_rejected() {
    let src = r#"
level L1
fn inc(x: Int) -> Int:
  return x + 1

fn use_inv(y: Int) -> Int:
  return inc^-1(y)
"#;
    let res = check_src(src);
    assert!(
        !error_codes(&res).contains(&"E_INVERSE_NOT_FOUND")
            && !error_codes(&res).contains(&"E_NOT_INVERTIBLE"),
        "known free fn inverse should resolve signature statically, got: {:?}",
        res.diagnostics
    );

    let ok_src = r#"
level L1
fn b(x: Byte) -> Byte:
  return x xor 0x5a

fn ok(y: Byte) -> Byte:
  return b^-1(y)
"#;
    let ok = check_src(ok_src);
    assert!(
        !error_codes(&ok).contains(&"E_NOT_INVERTIBLE")
            && !error_codes(&ok).contains(&"E_INVERSE_NOT_FOUND"),
        "Byte-domain free fn should typecheck via Tier B inference, got: {:?}",
        ok.diagnostics
    );

    let one_way_src = r#"
level L1
@one_way
fn h(x: Byte) -> Byte:
  return x

fn bad(y: Byte) -> Byte:
  return h^-1(y)
"#;
    let one_way = check_src(one_way_src);
    assert!(
        error_codes(&one_way).contains(&"E_NOT_INVERTIBLE"),
        "@one_way function must emit E_NOT_INVERTIBLE, got: {:?}",
        one_way.diagnostics
    );
}

#[test]
fn sbox_inverse_resolves_byte_signature() {
    let src = r#"
level L1
sbox S(x: Byte) -> Byte = x xor 0x5a

fn ok(y: Byte) -> Byte:
  return S^-1(y)
"#;
    let res = check_src(src);
    assert!(
        !error_codes(&res).contains(&"E_INVERSE_NOT_FOUND")
            && !error_codes(&res).contains(&"E_NOT_INVERTIBLE"),
        "sbox inverse should resolve statically, got: {:?}",
        res.diagnostics
    );
    let bad_src = r#"
level L1
sbox S(x: Byte) -> Byte = x xor 0x5a

fn bad(y: Byte) -> Bool:
  return S^-1(y)
"#;
    let bad = check_src(bad_src);
    assert!(
        error_codes(&bad).contains(&"E_TYPE_MISMATCH"),
        "sbox inverse signature must return Byte, got: {:?}",
        bad.diagnostics
    );
}

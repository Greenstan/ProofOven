#![cfg(test)]
#![forbid(unsafe_code)]

//! W6-C2 regression tests for `invert/`, `attrs/`, `lower/`, `schemes/`,
//! `protocol_check.rs`, `stdlib_api.rs`, and `names.rs`.

use proofoven_ir::invert::{context_from_source_file, derive_inverse, format_fn_decl};
use proofoven_ir::lower_and_check;
use proofoven_ir::names::{is_import_mangled, is_internal_name};
use proofoven_ir::stdlib_api::lookup_deprecated_alias_path;
use proofoven_syntax::{parse, Level};

fn check_codes(src: &str) -> Result<Vec<String>, String> {
    let ast = parse(src).map_err(|e| format!("parse failed: {e:?}\n{src}"))?;
    let res = lower_and_check(ast);
    Ok(res.diagnostics.into_iter().map(|d| d.code).collect())
}

fn check_err_codes(src: &str) -> Result<Vec<String>, String> {
    let ast = parse(src).map_err(|e| format!("parse failed: {e:?}\n{src}"))?;
    let res = lower_and_check(ast);
    Ok(res
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == proofoven_ir::Severity::Error)
        .map(|d| d.code)
        .collect())
}

fn derive_src(src: &str, name: &str, wrt: &str) -> Result<String, String> {
    let ast = parse(src).map_err(|e| format!("parse failed: {e:?}\n{src}"))?;
    let ctx = context_from_source_file(&ast);
    let Some(decl) = ctx.functions.get(name).cloned() else {
        return Err(format!("missing fn `{name}`"));
    };
    derive_inverse(&decl, wrt, &ctx)
        .map(|d| format_fn_decl(&d))
        .map_err(|e| e.to_string())
}

#[test]
fn invert_swap_pair_if_dead_ctx_and_feistel_temps() -> Result<(), String> {
    let swap = derive_src(
        "fn enc(m: (Bits(8), Bits(8))) -> (Bits(8), Bits(8)):\n  (l, r) = m\n  (l, r) = (r, l)\n  return (l, r)\n",
        "enc",
        "m",
    )?;
    assert!(swap.contains("(r, l)"), "SwapPair must emit (r, l), got:\n{swap}");

    let if_bad = derive_src(
        "fn enc(m: Bits(8)) -> Bits(8):\n  x = m\n  if true:\n    x = 0:8\n  return x\n",
        "enc",
        "m",
    );
    assert!(if_bad.is_err(), "if true: x = 0:8 must be rejected");

    let if_ok = derive_src(
        "fn enc(mode: Int, m: Bits(8), k1: Bits(8), k2: Bits(8)) -> Bits(8):\n  x = m\n  if mode == 1:\n    x = x xor k1\n  else:\n    x = x xor k2\n  return x\n",
        "enc",
        "m",
    )?;
    assert!(if_ok.contains("if mode == 1"), "expected preserved if branch, got:\n{if_ok}");

    let dead = derive_src(
        "fn enc(k: Bits(8), m: Bits(8)) -> Bits(8):\n  a = m xor k\n  dead = a xor 0xFF:8\n  return a\n",
        "enc",
        "m",
    )?;
    assert!(!dead.contains("0xFF") && !dead.contains("255"), "dead assign leaked:\n{dead}");

    let ctx_reassign = derive_src(
        "fn enc(k: Bits(8), m: Bits(8)) -> Bits(8):\n  rk = k xor 1:8\n  x = m xor rk\n  rk = k xor 2:8\n  x = x xor rk\n  return x\n",
        "enc",
        "m",
    );
    assert!(ctx_reassign.is_err(), "reassigned context var must be rejected");

    let loop_rk = derive_src(
        "fn enc(k: Bits(8), m: Bits(8)) -> Bits(8):\n  rk = k\n  x = m\n  for r in 0..3:\n    rk = rk + 1:8\n    x = x xor rk\n  return x\n",
        "enc",
        "m",
    );
    assert!(loop_rk.is_err(), "stateful loop context mutation must be rejected");

    let temps = derive_src(
        "fn enc(k: Bits(8), m: (Bits(8), Bits(8))) -> (Bits(8), Bits(8)):\n  (l, r) = m\n  t1 = r\n  t2 = l xor (t1 + k)\n  (l, r) = (t1, t2)\n  return (l, r)\n",
        "enc",
        "m",
    )?;
    assert!(!temps.contains("t1"), "undefined temp t1 leaked:\n{temps}");
    Ok(())
}

#[test]
fn invert_algebraic_rejections_and_const_modulus() -> Result<(), String> {
    assert!(derive_src(
        "fn enc(k: Byte, m: Byte) -> Byte:\n  return (m + k) % 2\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "fn enc(m: Byte) -> Byte:\n  return m^3\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "fn enc(m: Word(32)) -> Word(32):\n  return m^3\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "fn enc(m: Z(256)) -> Z(256):\n  return m^3\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "fn enc(m: Z(15)) -> Z(15):\n  return m^3\n",
        "enc",
        "m",
    )
    .is_ok());

    let mat_r = derive_src(
        "field F = GF(2^8, X^8 + X^4 + X^3 + X + 1)\nconst M = Matrix(F, [[2, 1], [1, 2]])\nfn enc(m: Matrix) -> Matrix:\n  return m * M\n",
        "enc",
        "m",
    )?;
    assert!(mat_r.contains("* M^-1"), "right-mul must invert on right:\n{mat_r}");

    assert!(derive_src(
        "fn enc(m: Byte[8]) -> Byte[4]:\n  return [m[i] | i in 0..4]\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "sbox BadS(x: Byte) -> Byte = [0, 0, 1, 2]\nfn enc(m: Byte) -> Byte:\n  return BadS(m)\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "fn zero_out(x: Bits(8)) -> Bits(8):\n  return 0:8\nfn enc(m: Bits(8)) -> Bits(8):\n  return zero_out(m)\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "fn dup(m: Bits(8)) -> (Bits(8), Bits(8)):\n  return (m, m)\n",
        "dup",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "fn enc(k: Z(6), m: Z(6)) -> Z(6):\n  a = 2\n  return (m * a) + k\n",
        "enc",
        "m",
    )
    .is_err());
    assert!(derive_src(
        "const Q = 17\nfn enc(k: Z(Q), m: Z(Q)) -> Z(Q):\n  return (3 * m) + k\n",
        "enc",
        "m",
    )
    .is_ok());

    let noninv_alias = check_err_codes(
        "level L1\nscheme NonInv64 is SymEnc:\n  fn encrypt(k: Bits(64), m: Bits(64)) -> Bits(64):\n    return 0:64\n  decrypt = encrypt^-1\n",
    )?;
    assert!(
        noninv_alias.iter().any(|c| c == "E_NOT_INVERTIBLE"),
        "expected E_NOT_INVERTIBLE for NonInv64 scheme alias, got: {noninv_alias:?}"
    );
    Ok(())
}

#[test]
fn attrs_pow_dos_conflicts_and_unknown_roles() -> Result<(), String> {
    let dos = check_err_codes(
        "level L1\n@correctness(delta = (2^4096)^512)\nscheme S is BlockCipher:\n  fn keygen() -> Bits(8):\n    k <-$ Bits(8)\n    return k\n  fn encrypt(k: Bits(8), m: Bits(8)) -> Bits(8):\n    return m xor k\n  decrypt = encrypt^-1\n",
    )?;
    assert!(dos.iter().any(|c| c == "E_ATTR_INVALID_ARG"), "got: {dos:?}");

    let conflicts = check_err_codes(
        "level L1\n@no_auto_test\n@auto_test(trials = 100)\n@correctness(delta = 2^-128)\n@correctness(delta = 2^-64)\nscheme S is BlockCipher:\n  fn keygen() -> Bits(8):\n    k <-$ Bits(8)\n    return k\n  @roles(msg = \"nope\")\n  fn encrypt(k: Bits(8), m: Bits(8)) -> Bits(8):\n    return m xor k\n  decrypt = encrypt^-1\n",
    )?;
    assert!(
        conflicts.iter().filter(|c| c.as_str() == "E_ATTR_INVALID_ARG").count() >= 3,
        "expected >= 3 E_ATTR_INVALID_ARG diagnostics, got: {conflicts:?}"
    );

    let proto_conflict = check_err_codes(
        "level L1\n@concurrent\n@sequential\nprotocol P:\n  parties: A, B\n  round 1:\n    A -> B: 1\n",
    )?;
    assert!(proto_conflict.iter().any(|c| c == "E_ATTR_INVALID_ARG"));

    let fn_conflict = check_err_codes(
        "level L1\n@one_way\n@inverse(f)\nfn f_inv(x: Int) -> Int:\n  return x\nfn f(x: Int) -> Int:\n  return x\n",
    )?;
    assert!(fn_conflict.iter().any(|c| c == "E_ATTR_INVALID_ARG"));
    Ok(())
}

#[test]
fn lower_reduction_methods_guards_qualification_and_level() -> Result<(), String> {
    let red_errs = check_err_codes(
        "level L2\nalgebra G:\n  type Elem\nassumption DDH(G):\n  x <-$ Bits(8)\n  return x\nreduction R(ch) for DDH(G):\n  @totally_bogus_attr(1, 2)\n  @constant_time\n  fn secret_oracle(secret_k: Bits(8)) -> Bits(8):\n    if secret_k == 0:8:\n      return secret_k xor 0xFF:8\n    return 0:8\n",
    )?;
    assert!(red_errs.iter().any(|c| c == "E_UNKNOWN_ATTR"), "got: {red_errs:?}");
    assert!(red_errs.iter().any(|c| c == "E_TYPE_SECRET_BRANCH"), "got: {red_errs:?}");

    let a1 = parse("level L2\nreduction R(ch) for DDH(G):\n  fn h() -> Int:\n    return 1\n")
        .map_err(|e| format!("{e:?}"))?;
    let a2 = parse("level L2\nreduction R(ch) for DDH(G):\n  fn h() -> Int:\n    print(\"trace\")\n    return 1\n")
        .map_err(|e| format!("{e:?}"))?;
    let r1 = lower_and_check(a1);
    let r2 = lower_and_check(a2);
    assert_eq!(r1.ir.proof_pure_digest, r2.ir.proof_pure_digest);
    assert!(r2.ir.stripped_non_semantic_count > r1.ir.stripped_non_semantic_count);

    let fake_replay = lower_and_check(
        parse("level L2\nprotocol P:\n  parties: A, B\n  round r in 1..4:\n    A -> B: 10\n    B:\n      a = 1\n      assert(a == 2 - 1)\n")
            .map_err(|e| format!("{e:?}"))?,
    );
    assert!(!fake_replay.ir.proto_items[0].has_replay_guard);

    let fake_heal = lower_and_check(
        parse("level L2\nprotocol P threat: Mobile(threshold: 1):\n  cohort V(3, threshold: 1)\n  on_heal(v):\n    dummy = 42\n")
            .map_err(|e| format!("{e:?}"))?,
    );
    assert!(
        fake_heal.diagnostics.iter().any(|d| d.code == "W_MOBILE_ON_HEAL_NO_REFRESH"),
        "dummy = 42 must warn W_MOBILE_ON_HEAL_NO_REFRESH, got: {:?}",
        fake_heal.diagnostics
    );

    let qual = lower_and_check(
        parse("level L3\nmodule M1:\n  protocol P:\n    parties: A, B\n    round 1:\n      A -> B: 1\nmodule M2:\n  protocol P:\n    parties: A, B\n    round 1:\n      A -> B: 2\nmodule Hide:\n  level L0\n")
            .map_err(|e| format!("{e:?}"))?,
    );
    let pnames: Vec<&str> = qual.ir.proto_items.iter().map(|p| p.name.as_str()).collect();
    assert_eq!(pnames, vec!["M1.P", "M2.P"]);
    assert_eq!(qual.ir.level, Level::L3);
    Ok(())
}

#[test]
fn schemes_multikind_aead_alias_notions_defaults_and_roles() -> Result<(), String> {
    let multi = check_err_codes(
        "level L2\nscheme Multi is SymEnc + MAC:\n  fn keygen() -> Bits(128):\n    k <-$ Bits(128)\n    return k\n  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):\n    return m xor k\n  fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):\n    return c xor k\n  fn tag(k: Bits(128), m: Bytes) -> Bits(128):\n    return k\n  fn verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Int:\n    return 1\n",
    )?;
    assert!(!multi.iter().any(|c| c == "E_SCHEME_KIND_MISMATCH"), "got: {multi:?}");
    assert!(multi.iter().any(|c| c == "E_SCHEME_CONTRACT_TYPE_MISMATCH"), "got: {multi:?}");

    let fake_aead = check_err_codes(
        "level L2\nscheme FakeAEAD is AEAD:\n  fn keygen() -> Bits(128):\n    k <-$ Bits(128)\n    return k\n  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):\n    return m xor k\n  fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):\n    return c xor k\n",
    )?;
    assert!(fake_aead.iter().any(|c| c == "E_SCHEME_CONTRACT_MISSING_PARAM"), "got: {fake_aead:?}");
    assert!(fake_aead.iter().any(|c| c == "E_SCHEME_CONTRACT_TYPE_MISMATCH"), "got: {fake_aead:?}");

    let bad_alias = check_err_codes(
        "level L2\nfn bogus(a: Str, b: Str, c: Str) -> Bool:\n  return true\nscheme AliasBypass is SymEnc:\n  fn keygen() -> Bits(128):\n    k <-$ Bits(128)\n    return k\n  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):\n    return m xor k\n  decrypt = bogus\n",
    )?;
    assert!(!bad_alias.is_empty(), "decrypt = bogus must emit errors");

    let missing_alias = check_err_codes(
        "level L2\nscheme MissingAlias is SymEnc:\n  fn keygen() -> Bits(128):\n    k <-$ Bits(128)\n    return k\n  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):\n    return m xor k\n  decrypt = nonexistent_fn\n",
    )?;
    assert!(missing_alias.iter().any(|c| c == "E_SCHEME_INVALID_MEMBER"), "got: {missing_alias:?}");

    let bad_notion = check_err_codes(
        "level L2\nscheme MyAES is BlockCipher:\n  fn keygen() -> Bits(128):\n    k <-$ Bits(128)\n    return k\n  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):\n    return m xor k\n  fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):\n    return c xor k\nscheme MyMAC is MAC:\n  fn keygen() -> Bits(128):\n    k <-$ Bits(128)\n    return k\n  fn tag(k: Bits(128), m: Bytes) -> Bits(128):\n    return k\n  fn verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:\n    return true\ntheorem T1\n  claim: MyAES is KEM_IND_CPA\nproof:\n  by admit\ntheorem T2\n  claim: MyMAC is IND_CPA\nproof:\n  by admit\n",
    )?;
    assert!(
        bad_notion.iter().filter(|c| c.as_str() == "E_SCHEME_KIND_MISMATCH").count() >= 2,
        "expected E_SCHEME_KIND_MISMATCH for both T1 and T2, got: {bad_notion:?}"
    );

    let defaults_ok = check_err_codes(
        "level L2\nscheme DefaultSym is SymEnc:\n  fn keygen() -> Bits(128):\n    k <-$ Bits(128)\n    return k\n  fn encrypt(k: Bits(128), pt: Bits(128), opt: Int = 16) -> Bits(128):\n    return pt xor k\n  fn decrypt(k: Bits(128), ct: Bits(128), opt: Int = 16) -> Bits(128):\n    return ct xor k\n",
    )?;
    assert!(defaults_ok.is_empty(), "default params must succeed, got: {defaults_ok:?}");

    let renamed_mac = check_codes(
        "level L2\nscheme AlphaMAC is MAC:\n  fn keygen() -> Bits(128):\n    material <-$ Bits(128)\n    return material\n  fn tag(material: Bits(128), msg: Bytes) -> Bits(128):\n    return material\n  fn verify(material: Bits(128), msg: Bytes, sig: Bits(128)) -> Bool:\n    return true\n",
    )?;
    assert!(!renamed_mac.iter().any(|c| c == "E_SCHEME_ROLE_AMBIGUOUS"), "got: {renamed_mac:?}");
    Ok(())
}

#[test]
fn protocol_check_stdlib_api_and_names() -> Result<(), String> {
    let hdr_errs = check_err_codes(
        "level L2\nimport std.assump.DDH\nfn unrelated_helper(bogus_arg: Int) -> Int:\n  return bogus_arg\nprotocol P\n  requires NonExistentGarbage and FakeThing, not AnotherFake\n  assuming DDH(bogus_arg)\n  oracles H1: totally_fake.ROM(\"tag\"), H2: RandomOracle(\"\")\n  parties: A, B\n:\n  round 1:\n    A -> B: 1\nscenario \"dup\" for P:\n  parties: A honest, A semi-honest\nstub BadStub:\n  properties: [AEAD]\n  forbid: [AEAD]\n",
    )?;
    assert!(
        hdr_errs.iter().filter(|c| c.as_str() == "E_PROVER_UNKNOWN_ASSUMPTION").count() >= 3,
        "expected >= 3 E_PROVER_UNKNOWN_ASSUMPTION, got: {hdr_errs:?}"
    );
    assert!(hdr_errs.iter().any(|c| c == "E_PROVER_UNKNOWN_ASSUMPTION_ARG"), "got: {hdr_errs:?}");
    assert!(hdr_errs.iter().any(|c| c == "E_DUPLICATE_DECL"), "got: {hdr_errs:?}");
    assert!(hdr_errs.iter().any(|c| c == "E_TYPE_MISMATCH"), "got: {hdr_errs:?}");

    assert!(lookup_deprecated_alias_path("std.list.append").is_none());
    assert!(lookup_deprecated_alias_path("totally_fake.ROM").is_none());
    assert!(lookup_deprecated_alias_path("std.crypto.HMAC_SHA256").is_some());
    assert!(lookup_deprecated_alias_path("append").is_some());

    assert!(!is_import_mangled("__mac_tag"));
    assert!(!is_internal_name("__mac_tag"));
    assert!(!is_import_mangled("__m0_helper"));
    assert!(!is_internal_name("__secret__key"));
    assert!(!is_internal_name("__state__init"));
    assert!(is_import_mangled("__m0123456789abcdef_legacy"));
    assert!(is_internal_name("__sMyShift__encrypt"));
    Ok(())
}

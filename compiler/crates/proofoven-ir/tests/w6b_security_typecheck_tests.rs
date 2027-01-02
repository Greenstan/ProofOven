#![cfg(test)]

use proofoven_ir::{DiagnosticEnvelope, Severity, lower_and_check};

fn check_src(src: &str) -> Result<Vec<DiagnosticEnvelope>, String> {
    let ast = proofoven_syntax::parse(src)
        .map_err(|e| format!("parse error: {e:?}\nsource:\n{src}"))?;
    Ok(lower_and_check(ast).diagnostics)
}

fn assert_error(src: &str, code: &str, label: &str) {
    match check_src(src) {
        Ok(diags) => assert!(
            diags.iter().any(|d| d.severity == Severity::Error && d.code == code),
            "{label}: expected error {code}, got: {diags:?}"
        ),
        Err(msg) => assert!(false, "{label}: {msg}"),
    }
}

fn assert_no_code(src: &str, code: &str, label: &str) {
    match check_src(src) {
        Ok(diags) => assert!(
            !diags.iter().any(|d| d.code == code),
            "{label}: did not expect {code}, got: {diags:?}"
        ),
        Err(msg) => assert!(false, "{label}: {msg}"),
    }
}

// ---------------------------------------------------------------------------
// 1. DEEP-SYN-06 / DS:EXT-GW5-144 — @constant_time
// ---------------------------------------------------------------------------

#[test]
fn ct_param_secret_attr_named_args_lambda_and_module_scoping() {
    assert_error(
        "@constant_time\nfn f(x: Bits(128) [secret]) -> Bits(128):\n  if x == 0:128:\n    return 1:128\n  return 0:128\n",
        "E_TYPE_SECRET_BRANCH",
        "Param.attrs [secret] must taint non-secret-named parameter",
    );
    assert_error(
        "fn helper_branch(a: Int, b: Int) -> Int:\n  if a == 0:\n    return 1\n  return 2\n@constant_time\nfn swapped(s: Secret(Int)) -> Int:\n  return helper_branch(b = 0, a = s)\n",
        "E_TYPE_SECRET_BRANCH",
        "swapped named args helper_branch(b = 0, a = s) must taint formal param a",
    );
    assert_no_code(
        "fn helper_branch(a: Int, b: Int) -> Int:\n  if a == 0:\n    return 1\n  return 2\n@constant_time\nfn safe_named(s: Secret(Int)) -> Int:\n  return helper_branch(a = 0, b = s)\n",
        "E_TYPE_SECRET_BRANCH",
        "named arg helper_branch(a = 0, b = s) leaves formal param a public",
    );
    assert_error(
        "@constant_time\nfn via_lambda(s: Secret(Int)) -> Int:\n  f = (x) => if x == 0 then 1 else 2\n  return f(s)\n",
        "E_TYPE_SECRET_BRANCH",
        "local lambda invoked with secret arg must be checked",
    );
    assert_error(
        "@constant_time\nfn via_lambda_ret(s: Secret(Int)) -> Int:\n  id = (x) => x\n  y = id(s)\n  if y == 0:\n    return 1\n  return 0\n",
        "E_TYPE_SECRET_BRANCH",
        "secret returned through local lambda must propagate taint",
    );
    assert_error(
        "@constant_time\nfn via_iife(s: Secret(Int)) -> Int:\n  return ((x) => if x == 0 then 1 else 2)(s)\n",
        "E_TYPE_SECRET_BRANCH",
        "immediately invoked lambda with secret arg must be checked",
    );
    assert_error(
        "module Real:\n  fn helper(x: Int) -> Int:\n    if x == 0:\n      return 1\n    return 2\n  @constant_time\n  fn leaky(s: Secret(Int)) -> Int:\n    return helper(s)\nmodule Dummy:\n  fn helper(x: Int) -> Int:\n    return 0\n",
        "E_TYPE_SECRET_BRANCH",
        "cross-module fn_map must not let Dummy.helper shadow Real.helper",
    );
    assert_no_code(
        "module Real:\n  fn helper(x: Int) -> Int:\n    if x == 0:\n      return 1\n    return 2\n  @constant_time\n  fn safe_qual(s: Secret(Int)) -> Int:\n    return Dummy.helper(s)\nmodule Dummy:\n  fn helper(x: Int) -> Int:\n    return 0\n",
        "E_TYPE_SECRET_BRANCH",
        "explicitly qualified Dummy.helper(s) must resolve to Dummy.helper",
    );
}

#[test]
fn ct_verify_assert_recv_pow_and_modpow() {
    assert_error(
        "@constant_time\nfn f(s: Secret(Bits(128))) -> Bits(128):\n  verify s == 0:128 else abort(\"leak\")\n  return 0:128\n",
        "E_TYPE_SECRET_BRANCH",
        "secret verify condition must emit E_TYPE_SECRET_BRANCH",
    );
    assert_error(
        "@constant_time\nfn f(s: Secret(Bits(128))) -> Bits(128):\n  assert(s == 0:128, \"leak\")\n  return 0:128\n",
        "E_TYPE_SECRET_BRANCH",
        "secret assert condition must emit E_TYPE_SECRET_BRANCH",
    );
    assert_error(
        "@constant_time\nfn f(s: Secret(Bits(128))) -> Bits(128):\n  x <- s\n  if x == 0:128:\n    return 1:128\n  return 0:128\n",
        "E_TYPE_SECRET_BRANCH",
        "Stmt::Recv from secret must taint bound variable",
    );
    for (label, expr) in [
        ("pow op", "2 ^ s"),
        ("mod_pow call", "mod_pow(2, s, 17)"),
        ("modpow call", "modpow(2, s, 17)"),
        ("pow call", "pow(2, s)"),
        ("method mod_pow", "b.mod_pow(s, 17)"),
    ] {
        let src = format!("@constant_time\nfn f(b: Int, s: Secret(Int)) -> Int:\n  return {expr}\n");
        assert_error(&src, "E_TYPE_SECRET_VARTIME_OP", label);
    }
    assert_no_code(
        "@constant_time\nfn f(s: Secret(Int)) -> Int:\n  a = pow(s, 2)\n  b = mod_pow(2, declassify(s), 17)\n  return a + b\n",
        "E_TYPE_SECRET_VARTIME_OP",
        "public constant exponent and declassified exponent must pass",
    );
}

// ---------------------------------------------------------------------------
// 2. DEEP-SYN-07 / DS:EXT-GW5-183 — Linear QReg/Qubit no-cloning
// ---------------------------------------------------------------------------

#[test]
fn linear_aliases_structs_enums_and_user_producers() {
    assert_error(
        "type MyQ = QReg\nfn f(q: MyQ) -> (MyQ, MyQ):\n  return (q, q)\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "type alias MyQ = QReg must be tracked as linear",
    );
    assert_error(
        "struct QBox:\n  q: QReg\nfn f(b: QBox) -> (QReg, QReg):\n  return (b.q, b.q)\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "struct containing QReg field must be tracked as linear",
    );
    assert_error(
        "enum QOpt:\n  SomeQ(QReg)\n  NoQ\nfn f(w: QOpt) -> (QOpt, QOpt):\n  return (w, w)\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "enum containing QReg variant payload must be tracked as linear",
    );
    assert_error(
        "fn make_q() -> QReg:\n  return qalloc(1)\nfn f() -> (QReg, QReg):\n  q = make_q()\n  return (q, q)\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "user function returning QReg must produce a live linear binding",
    );
}

#[test]
fn linear_map_comps_slice_io_recv_and_helper_calls() {
    for (label, body) in [
        ("map dup", "m = { \"a\": q, \"b\": q }\n  return m"),
        ("list comp", "xs = [q | i in 0..2]\n  return xs"),
        ("set comp", "xs = {q | i in 0..2}\n  return xs"),
        ("slice then measure", "s = q[0..1]\n  return measure(q)"),
        ("double print", "print(q)\n  print(q)\n  return 0"),
        ("double log", "log(q)\n  log(q)\n  return 0"),
        ("leak then measure", "leak(q = q)\n  return measure(q)"),
        ("recv then measure", "x <- q\n  return measure(q)"),
    ] {
        let src = format!("fn f():\n  q = qalloc(1)\n  {body}\n");
        assert_error(&src, "E_TYPE_LINEAR_USE_AFTER_MOVE", label);
    }
    assert_error(
        "fn steal(q: QReg) -> Int:\n  return measure(q)\nfn f(q: QReg) -> Int:\n  steal(q)\n  return measure(q)\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "arbitrary user helper call must consume linear arg",
    );
    assert_no_code(
        "fn steal(q: QReg) -> Int:\n  return measure(q)\nfn f(q: QReg) -> (Int, Int):\n  x = steal(q)\n  return (x, x)\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "classical Int return from steal(q) must be freely reusable",
    );
}

// ---------------------------------------------------------------------------
// 3. DEEP-SYN-08 / DS:EXT-GW5-146/184 — decreases termination
// ---------------------------------------------------------------------------

#[test]
fn decreases_qualified_indirect_ho_mutual_and_signed_zero_gaps() {
    assert_error(
        "level L3\nmodule M:\n  fn qual_loop(n: Int) -> Int:\n    return M.qual_loop(n)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "module-qualified self-call M.qual_loop(n) must be detected",
    );
    assert_error(
        "level L3\nfn indirect_loop(n: Int) -> Int:\n  g = indirect_loop\n  return g(n)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "indirect function-value self-call g(n) must be detected",
    );
    assert_error(
        "level L3\nfn apply(cb, n):\n  return cb(n)\nfn ho_loop(n):\n  return apply(ho_loop, n)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "higher-order callback self-call apply(ho_loop, n) must be detected",
    );
    assert_error(
        "level L3\nmodule A:\n  fn fa(n: Nat) -> Nat:\n    return B.fb(n)\nmodule B:\n  fn fb(n: Nat) -> Nat:\n    return A.fa(n)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "cross-module mutual recursion SCC must require decreases at L3",
    );
    assert_error(
        "level L1\nfn half_a(n: Nat) -> Nat decreases n:\n  return half_b(n)\nfn half_b(n: Nat) -> Nat:\n  return half_a(n)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "mutual call to unannotated callee must not silently skip decreases check",
    );
    assert_error(
        "level L3\nfn unannot(n) decreases n:\n  return unannot(n - 1)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "unannotated parameter in decreases must prove non-negativity",
    );
    assert_error(
        "level L3\nfn zero_div(n: Nat) -> Nat decreases n:\n  return zero_div(n / 2)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "n / 2 without n > 0 guard loops at n == 0",
    );
    assert_error(
        "level L3\nfn zero_shr(n: Int) -> Int decreases n:\n  if n >= 0:\n    return zero_shr(n >> 1)\n  return 0\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "n >> 1 with only n >= 0 guard loops at n == 0",
    );
    assert_error(
        "level L3\nfn zero_sub(n: Int) -> Int decreases n:\n  if n >= 0:\n    return zero_sub(n - 1)\n  return 0\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "signed Int n - 1 with only n >= 0 descends to -1",
    );
    assert_no_code(
        "level L3\nmodule M:\n  fn f(n: Nat) -> Nat decreases n:\n    if n == 0:\n      return 0\n    return M.f(n - 1)\n",
        "E_LEAN_TERMINATION_UNPROVED",
        "guarded module-qualified decreasing call must pass",
    );
}

// ---------------------------------------------------------------------------
// 4. DEEP-SYN-09 / DS:EXT-GW5-145 & R4-IR-08 (RT-3-15/16) — Cross-party & wire
// ---------------------------------------------------------------------------

#[test]
fn cross_party_no_uppercase_heuristic_projections_and_global_shadow() {
    assert_error(
        "level L2\nprotocol XpWrap:\n  parties: [Alice, Bob]\n  round 1:\n    Alice:\n      sk <-$ Bits(128)\n    Alice -> Bob: Wrap(sk)\n  round 2:\n    Bob:\n      x = sk\n      output x\n",
        "E_TYPE_CROSS_PARTY_READ",
        "inline Alice -> Bob: Wrap(sk) must not expose sk to Bob",
    );
    assert_error(
        "level L2\nfn HKDF(k: Int, salt: Int) -> Int:\n  return k + salt\nprotocol XpHkdf:\n  parties: [Alice, Bob]\n  round 1:\n    Alice:\n      sk = 123\n      salt = 1\n    Alice -> Bob: HKDF(sk, salt)\n  round 2:\n    Bob:\n      output sk\n",
        "E_TYPE_CROSS_PARTY_READ",
        "HKDF(sk, salt) must not expose sk to Bob",
    );
    assert_error(
        "level L2\nprotocol XpPair:\n  parties: [Alice, Bob]\n  round 1:\n    Alice:\n      sk <-$ Bits(128)\n      pair = (1, sk)\n    Alice -> Bob: pair.0\n  round 2:\n    Bob:\n      x = pair.1\n      output x\n",
        "E_TYPE_CROSS_PARTY_READ",
        "sending pair.0 must not expose pair.1",
    );
    assert_no_code(
        "level L2\nprotocol XpPairOk:\n  parties: [Alice, Bob]\n  round 1:\n    Alice:\n      sk <-$ Bits(128)\n      pair = (1, sk)\n    Alice -> Bob: pair.0\n  round 2:\n    Bob:\n      x = pair.0\n      output x\n",
        "E_TYPE_CROSS_PARTY_READ",
        "reading the exact transmitted projection pair.0 must pass",
    );
    assert_error(
        "level L2\nprotocol XpMap:\n  parties: [Alice, Bob]\n  round 1:\n    Alice:\n      m = { \"pub\": 1, \"sk\": 2 }\n    Alice -> Bob: m[\"pub\"]\n  round 2:\n    Bob:\n      x = m[\"sk\"]\n      output x\n",
        "E_TYPE_CROSS_PARTY_READ",
        "sending m[\"pub\"] must not expose m[\"sk\"]",
    );
    assert_error(
        "level L2\nconst sk = 0:128\nprotocol XpGlobal:\n  parties: [Alice, Bob]\n  round 1:\n    Alice:\n      sk <-$ Bits(128)\n    Alice -> Bob: 1\n  round 2:\n    Bob:\n      x = sk\n      output x\n",
        "E_TYPE_CROSS_PARTY_READ",
        "top-level const sk must not hide Alice-private sk from Bob",
    );
    assert_error(
        "level L2\nprotocol XpSenderArg:\n  parties: [Alice, Bob]\n  round 1:\n    Bob:\n      bob_sk <-$ Bits(128)\n  round 2:\n    Alice -> Bob: Wrap(bob_sk)\n",
        "E_TYPE_CROSS_PARTY_READ",
        "sender reading receiver-private var inside Wrap(...) arg must fail",
    );
}

#[test]
fn wire_arity_fifo_queue_and_unknown_arity_rt3_15_16() {
    assert_no_code(
        "level L2\nprotocol AliasPair:\n  parties: [A, B]\n  round 1:\n    A:\n      t = (10, 20)\n      m = t\n    A -> B: m\n  round 2:\n    B:\n      (x, y) <- recv A\n      output x\n",
        "E_TYPE_WIRE_ARITY_MISMATCH",
        "RT-3-15: tuple alias m = t preserves arity 2",
    );
    assert_no_code(
        "level L2\nfn make_pair():\n  return (10, 20)\nprotocol CallPair:\n  parties: [A, B]\n  round 1:\n    A:\n      m = make_pair()\n    A -> B: m\n  round 2:\n    B:\n      (x, y) <- recv A\n      output x\n",
        "E_TYPE_WIRE_ARITY_MISMATCH",
        "RT-3-15: unknown non-literal send arity must not default to 1",
    );
    assert_no_code(
        "level L2\nprotocol FifoOk:\n  parties: [A, B]\n  round 1:\n    A -> B: (10, 20)\n    A -> B: 99\n  round 2:\n    B:\n      (x, y) <- recv A\n      z <- recv A\n      output z\n",
        "E_TYPE_WIRE_ARITY_MISMATCH",
        "RT-3-16: FIFO receive queue matches first 2-tuple then scalar 99",
    );
    assert_error(
        "level L2\nprotocol FifoMismatch:\n  parties: [A, B]\n  round 1:\n    A -> B: (10, 20)\n    A -> B: 99\n  round 2:\n    B:\n      (x, y, z) <- recv A\n      output x\n",
        "E_TYPE_WIRE_ARITY_MISMATCH",
        "RT-3-16: FIFO front 2-tuple must mismatch 3-tuple recv",
    );
}

// ---------------------------------------------------------------------------
// 5. Routed R4-IR-09 #1-2 — Positional & alias stdlib arity checks
// ---------------------------------------------------------------------------

#[test]
fn stdlib_preferred_key_first_positional_and_alias_arity_checked() {
    for (label, src) in [
        ("AES_GCM(k)", "level L1\nimport std.crypto.AES_GCM\nfn f(k: Bytes):\n  return AES_GCM.encrypt(k)\n"),
        ("ChaCha20(k)", "level L1\nimport std.crypto.ChaCha20\nfn f(k: Bytes):\n  return ChaCha20.encrypt(k)\n"),
        ("Ascon(k)", "level L1\nimport std.crypto.Ascon\nfn f(k: Bytes):\n  return Ascon.encrypt(k)\n"),
        ("HMAC_SHA256(k)", "level L1\nfn f(k: Bytes):\n  return HMAC_SHA256(k)\n"),
        ("AES_GCM 7 args", "level L1\nimport std.crypto.AES_GCM\nfn f(k: Bytes):\n  return AES_GCM.encrypt(k, k, k, k, k, k, k)\n"),
        ("std.crypto.HMAC_SHA256 extra", "level L1\nfn f(k1: Bytes, k2: Bytes, m: Bytes):\n  return std.crypto.HMAC_SHA256(k1, m, 999, 888, key = k2)\n"),
        ("Ascon.seal bogus", "level L1\nimport std.crypto.Ascon\nfn f(k: Bytes):\n  return Ascon.seal(bogus = k)\n"),
    ] {
        assert_error(src, "E_TYPE_ARITY_MISMATCH", label);
    }
    assert_no_code(
        "level L1\nimport std.crypto.AES_GCM\nfn f(k: Bytes, n: Bytes, aad: Bytes, pt: Bytes, m: Bytes):\n  a = AES_GCM.encrypt(k, n, aad, pt)\n  b = HMAC_SHA256(k, m)\n  return (a, b)\n",
        "E_TYPE_ARITY_MISMATCH",
        "canonical arity PreferredKeyFirst calls must pass",
    );
}

// ---------------------------------------------------------------------------
// 6. Routed RT-4-12, RT-4-13, RT-5-4 — SchemeAlias shadowing, O(N), 3-seg/import
// ---------------------------------------------------------------------------

#[test]
fn scheme_alias_shadowing_imported_and_3seg_and_linear_chain() {
    assert_error(
        "level L1\nimport evilmod.{SHA256}\nscheme A = SHA256\n",
        "E_TYPE_MISMATCH",
        "RT-4-12: imported SHA256 must not fall back to stdlib catalog",
    );
    assert_error(
        "level L1\nconst SHA256 = 42\nscheme A = SHA256\n",
        "E_TYPE_MISMATCH",
        "RT-4-12: const SHA256 must shadow stdlib primitive and fail alias validation",
    );
    assert_no_code(
        "level L1\nimport extmod.{RealS}\nscheme A = RealS\n",
        "E_TYPE_MISMATCH",
        "RT-5-4: unqualified imported non-catalog scheme alias accepted",
    );
    assert_no_code(
        "level L1\nimport extmod\nscheme A = extmod.RealS\n",
        "E_TYPE_MISMATCH",
        "RT-5-4: qualified imported scheme alias accepted",
    );
    assert_no_code(
        "level L1\nmodule A:\n  module B:\n    scheme S:\n      fn id(x: Int) -> Int:\n        return x\nscheme Alias = A.B.S\n",
        "E_TYPE_MISMATCH",
        "RT-5-4: 3-segment nested module scheme alias accepted",
    );
    let mut chain = String::from("level L1\n");
    for i in 0..250 {
        chain.push_str(&format!("scheme A{i} = A{}\n", i + 1));
    }
    chain.push_str("scheme A250 = BaseSym\nscheme BaseSym:\n  fn id(x: Int) -> Int:\n    return x\n");
    assert_no_code(
        &chain,
        "E_TYPE_MISMATCH",
        "RT-4-13: long forward SchemeAlias chain resolves linearly",
    );
    assert_error(
        "level L1\nscheme C0 = C1\nscheme C1 = C0\n",
        "E_TYPE_MISMATCH",
        "RT-4-13: cyclic SchemeAlias chain rejected",
    );
}

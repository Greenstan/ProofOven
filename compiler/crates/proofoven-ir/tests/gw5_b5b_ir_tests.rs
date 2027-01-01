use std::fs;
use std::path::{Path, PathBuf};

use proofoven_ir::bigo::{validate_bigo_vary_range, MAX_VARY_SPAN};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::{BinOp, Expr, Span, Spanned};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("resolve repo root from CARGO_MANIFEST_DIR")
        .to_path_buf()
}

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|e| {
        panic!("expected source to parse cleanly, got errors: {e:?}\nsource:\n{src}")
    });
    lower_and_check(ast).diagnostics
}

fn has_error_code(diags: &[DiagnosticEnvelope], code: &str) -> bool {
    diags
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == code)
}

fn has_any_code(diags: &[DiagnosticEnvelope], code: &str) -> bool {
    diags.iter().any(|d| d.code == code)
}

// ---------------------------------------------------------------------------
// 1. DS:EXT-GW5-151 — Static bidirectional typechecking of Protocol,
//    Functionality, Game, and Simulator bodies (gw5_14_bad_xor_type_baked)
// ---------------------------------------------------------------------------

#[test]
fn gw5_14_bad_xor_type_baked_fixture_rejected_with_e_type_mismatch() {
    let path = repo_root()
        .join("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_14_bad_xor_type_baked.oven");
    let src = fs::read_to_string(&path).expect("read gw5_14_bad_xor_type_baked.oven");
    let diags = check_src(&src);
    assert!(
        has_error_code(&diags, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH on gw5_14_bad_xor_type_baked.oven, got: {diags:?}"
    );
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E_TYPE_MISMATCH" && d.verdict_impact == OvenVerdict::Raw),
        "expected Raw verdict impact for E_TYPE_MISMATCH, got: {diags:?}"
    );
}

#[test]
fn ext_gw5_151_typechecks_protocol_functionality_game_and_simulator_bodies() {
    // Protocol cross-party send preserves sampled Bits(128) type into receiver block.
    let proto_send_bad = r#"
level L1
protocol BadSendXor
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      na <-$ Bits(128)
    A -> B: na
  round 2:
    B:
      bad = na xor "a"
"#;
    let diags = check_src(proto_send_bad);
    assert!(
        has_error_code(&diags, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH when receiver XORs sent Bits(128) with Str: {diags:?}"
    );

    // Valid protocol XOR of two Bits(128) values passes without E_TYPE_MISMATCH.
    let proto_ok = r#"
level L1
protocol GoodXor
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      na <-$ Bits(128)
      nb <-$ Bits(128)
      ct = na xor nb
    A -> B: ct
"#;
    let diags_ok = check_src(proto_ok);
    assert!(
        !has_any_code(&diags_ok, "E_TYPE_MISMATCH"),
        "valid Bits(128) xor Bits(128) must not emit E_TYPE_MISMATCH: {diags_ok:?}"
    );

    // Functionality handler body.
    let func_bad = r#"
level L1
functionality FBad:
  parties: A
  on input(A, Go(x)):
    na <-$ Bits(128)
    ct = na xor "a"
    deliver(A, ct)
"#;
    let func_diags = check_src(func_bad);
    assert!(
        has_error_code(&func_diags, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH inside functionality handler: {func_diags:?}"
    );

    // Game body.
    let game_bad = r#"
level L3
game BadGame:
  x = 1 + true
  return x
"#;
    let game_diags = check_src(game_bad);
    assert!(
        has_error_code(&game_diags, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH inside game body: {game_diags:?}"
    );

    // Simulator body.
    let sim_bad = r#"
level L1
functionality F:
  parties: A
  on input(A, Go(x)):
    deliver(A, x)
protocol P
  realizes F
  parties: A, B
  threat active adversary (PPT)
:
  round 1:
    A -> B: 1
simulator SimBad for P realizing F:
  x = 1 + true
  return x
"#;
    let sim_diags = check_src(sim_bad);
    assert!(
        has_error_code(&sim_diags, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH inside simulator body: {sim_diags:?}"
    );
}

// ---------------------------------------------------------------------------
// 2. Kimi:RT-4-17 & Q3.8:EXT-GW5-18/19 — big_o vary range validation
// ---------------------------------------------------------------------------

#[test]
fn gw5_13_bigo_reversed_range_fixture_rejected() {
    let path = repo_root()
        .join("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_13_bigo_reversed_range.oven");
    let src = fs::read_to_string(&path).expect("read gw5_13_bigo_reversed_range.oven");
    let diags = check_src(&src);
    assert!(
        has_error_code(&diags, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH error on gw5_13_bigo_reversed_range.oven, got: {diags:?}"
    );
}

#[test]
fn bigo_vary_rejects_reversed_huge_and_non_int_lists() {
    for bad_vary in [
        "16..=1",
        "1..1000000",
        "1..99999999999999999999999",
        "1..2^1000",
        "[\"a\", \"b\"]",
    ] {
        let src = format!(
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: {bad_vary}))\n"
        );
        let diags = check_src(&src);
        assert!(
            has_error_code(&diags, "E_TYPE_MISMATCH"),
            "expected E_TYPE_MISMATCH for vary = (n: {bad_vary}), got: {diags:?}"
        );
    }

    for good_vary in ["1..16", "1..=16", "[1, 4, 16]"] {
        let src = format!(
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: {good_vary}))\n"
        );
        let diags = check_src(&src);
        assert!(
            !has_error_code(&diags, "E_TYPE_MISMATCH"),
            "valid vary = (n: {good_vary}) must pass cleanly, got: {diags:?}"
        );
    }
}

#[test]
fn validate_bigo_vary_range_unit_checks() {
    let sp = Span::default();
    assert!(validate_bigo_vary_range("n", &Expr::Int(3), &Expr::Int(2), false).is_some());
    assert!(validate_bigo_vary_range("n", &Expr::Int(5), &Expr::Int(5), true).is_none());
    assert!(
        validate_bigo_vary_range("n", &Expr::Int(0), &Expr::Int(MAX_VARY_SPAN + 1), false)
            .is_some()
    );
    assert!(
        validate_bigo_vary_range("n", &Expr::Int(0), &Expr::Int(MAX_VARY_SPAN), false).is_none()
    );
    assert!(
        validate_bigo_vary_range("n", &Expr::Int(70_000), &Expr::Int(70_001), false).is_some()
    );
    let huge_pow = Expr::Binary {
        op: BinOp::Pow,
        lhs: Box::new(Spanned::new(Expr::Int(2), sp)),
        rhs: Box::new(Spanned::new(Expr::Int(256), sp)),
    };
    assert!(validate_bigo_vary_range("n", &Expr::Int(1), &huge_pow, false).is_some());
    let compound_huge = Expr::Binary {
        op: BinOp::Add,
        lhs: Box::new(Spanned::new(
            Expr::Binary {
                op: BinOp::Pow,
                lhs: Box::new(Spanned::new(Expr::Int(2), sp)),
                rhs: Box::new(Spanned::new(Expr::Int(200), sp)),
            },
            sp,
        )),
        rhs: Box::new(Spanned::new(Expr::Int(1), sp)),
    };
    assert!(validate_bigo_vary_range("n", &Expr::Int(1), &compound_huge, false).is_some());
}

// ---------------------------------------------------------------------------
// 3. DS:EXT-GW5-146 — Signed Int decreases measures require non-negativity
// ---------------------------------------------------------------------------

#[test]
fn ext_gw5_146_rejects_unguarded_signed_int_decreases_and_accepts_guarded() {
    let unguarded_sub = r#"
level L3
fn f(n: Int) -> Int decreases n:
  if n == 0:
    return 0
  return f(n - 1)
"#;
    let diags = check_src(unguarded_sub);
    assert!(
        has_error_code(&diags, "E_LEAN_TERMINATION_UNPROVED"),
        "expected E_LEAN_TERMINATION_UNPROVED for unguarded Int `decreases n`: {diags:?}"
    );

    let unguarded_shr = r#"
level L3
fn f(n: Int) -> Int decreases n:
  if n == 0:
    return 0
  return f(n >> 1)
"#;
    let diags_shr = check_src(unguarded_shr);
    assert!(
        has_error_code(&diags_shr, "E_LEAN_TERMINATION_UNPROVED"),
        "expected E_LEAN_TERMINATION_UNPROVED for unguarded Int `n >> 1`: {diags_shr:?}"
    );

    let guarded_early = r#"
level L3
fn f(n: Int) -> Int decreases n:
  if n <= 0:
    return 0
  return f(n - 1)
"#;
    let diags_ok1 = check_src(guarded_early);
    assert!(
        !has_any_code(&diags_ok1, "E_LEAN_TERMINATION_UNPROVED"),
        "guarded `if n <= 0: return 0` Int measure must pass: {diags_ok1:?}"
    );

    let guarded_then = r#"
level L3
fn f(n: Int) -> Int decreases n:
  if n > 0:
    return f(n / 2)
  return 0
"#;
    let diags_ok2 = check_src(guarded_then);
    assert!(
        !has_any_code(&diags_ok2, "E_LEAN_TERMINATION_UNPROVED"),
        "guarded `if n > 0:` Int measure must pass: {diags_ok2:?}"
    );

    let guarded_neg_then_zero = r#"
level L3
fn f(n: Int) -> Int decreases n:
  if n < 0:
    return 0
  if n == 0:
    return 0
  return f(n - 1)
"#;
    let diags_ok3 = check_src(guarded_neg_then_zero);
    assert!(
        !has_any_code(&diags_ok3, "E_LEAN_TERMINATION_UNPROVED"),
        "guarded `if n < 0: return 0` before `if n == 0:` must pass: {diags_ok3:?}"
    );
}

// ---------------------------------------------------------------------------
// 4. DS:EXT-GW5-184 — Mutual recursion SCCs in check_decreases_measures
// ---------------------------------------------------------------------------

#[test]
fn ext_gw5_184_mutual_recursion_sccs_require_decreasing_measures_at_l3() {
    let missing_measures = r#"
level L3
fn even(n: Int) -> Bool:
  if n == 0:
    return true
  return odd(n + 1)
fn odd(n: Int) -> Bool:
  if n == 0:
    return false
  return even(n + 1)
"#;
    let diags = check_src(missing_measures);
    let term_count = diags
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "E_LEAN_TERMINATION_UNPROVED")
        .count();
    assert!(
        term_count >= 2,
        "expected E_LEAN_TERMINATION_UNPROVED on both even and odd, got: {diags:?}"
    );

    let non_decreasing_mutual = r#"
level L3
fn even(n: Nat) -> Bool decreases n:
  if n == 0:
    return true
  return odd(n + 1)
fn odd(n: Nat) -> Bool decreases n:
  if n == 0:
    return false
  return even(n + 1)
"#;
    let diags_nd = check_src(non_decreasing_mutual);
    assert!(
        has_error_code(&diags_nd, "E_LEAN_TERMINATION_UNPROVED"),
        "expected E_LEAN_TERMINATION_UNPROVED for non-decreasing mutual calls: {diags_nd:?}"
    );

    let three_cycle = r#"
level L3
fn a(n: Nat) -> Nat:
  if n == 0:
    return 0
  return b(n - 1)
fn b(n: Nat) -> Nat:
  return c(n)
fn c(n: Nat) -> Nat:
  return a(n)
"#;
    let diags_3 = check_src(three_cycle);
    let count_3 = diags_3
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "E_LEAN_TERMINATION_UNPROVED")
        .count();
    assert!(
        count_3 >= 3,
        "expected E_LEAN_TERMINATION_UNPROVED on all 3 functions in cycle: {diags_3:?}"
    );

    // Valid mutually recursive Nat functions + non-recursive wrapper.
    let valid_mutual = r#"
level L3
fn entry(n: Nat) -> Bool:
  return is_even(n)
fn is_even(n: Nat) -> Bool decreases n:
  if n == 0:
    return true
  return is_odd(n - 1)
fn is_odd(n: Nat) -> Bool decreases n:
  if n == 0:
    return false
  return is_even(n - 1)
"#;
    let diags_ok = check_src(valid_mutual);
    assert!(
        !has_any_code(&diags_ok, "E_LEAN_TERMINATION_UNPROVED"),
        "valid mutually recursive Nat functions and wrapper must pass: {diags_ok:?}"
    );
}

// ---------------------------------------------------------------------------
// 5. Kimi:RT-4-19 — Reject unknown colon algebra bounds
// ---------------------------------------------------------------------------

#[test]
fn rt_4_19_rejects_unknown_algebra_colon_bounds() {
    let bad = "level L1\nalgebra G : UnknownCurveXYZ\n";
    let diags = check_src(bad);
    assert!(
        has_error_code(&diags, "E_NAME_UNDEFINED"),
        "expected E_NAME_UNDEFINED for `algebra G : UnknownCurveXYZ`, got: {diags:?}"
    );

    let bad_dotted = "level L1\nalgebra G : Curve.UnknownCurve\n";
    let diags_dotted = check_src(bad_dotted);
    assert!(
        has_error_code(&diags_dotted, "E_NAME_UNDEFINED"),
        "expected E_NAME_UNDEFINED for `algebra G : Curve.UnknownCurve`, got: {diags_dotted:?}"
    );

    let ok = "level L1\nsecparam lambda = 128\nalgebra G : PrimeOrderGroup(lambda)\n";
    let diags_ok = check_src(ok);
    assert!(
        !has_any_code(&diags_ok, "E_NAME_UNDEFINED"),
        "known PrimeOrderGroup bound must pass: {diags_ok:?}"
    );
}

// ---------------------------------------------------------------------------
// 6. Kimi:RT-5-7 / RT-5-8 / RT-5-9 / RT-5-11 / RT-5-13
// ---------------------------------------------------------------------------

#[test]
fn rt_5_7_protocol_output_call_args_are_name_checked() {
    let bad = r#"
level L1
fn h(x: Int) -> Int:
  return x
protocol P:
  round 1:
    A:
      output h(no_such_xyz_123)
"#;
    let diags = check_src(bad);
    assert!(
        diags
            .iter()
            .any(|d| d.severity == Severity::Error
                && d.code == "E_NAME_UNDEFINED"
                && d.message.contains("no_such_xyz_123")),
        "expected E_NAME_UNDEFINED for `no_such_xyz_123` in `output h(...)`: {diags:?}"
    );

    let ok = r#"
level L1
fn h(x: Int) -> Int:
  return x
protocol P:
  round 1:
    A:
      x = 42
      output h(x)
"#;
    let diags_ok = check_src(ok);
    assert!(
        !has_any_code(&diags_ok, "E_NAME_UNDEFINED"),
        "defined argument in `output h(x)` must pass: {diags_ok:?}"
    );

    // Direct undefined arg in an undeclared symbolic constructor AND in a declared uppercase builtin.
    for (label, call_expr, bad_name) in [
        ("RoundCard", "RoundCard(no_such_ctor_arg_123)", "no_such_ctor_arg_123"),
        ("SHA256", "SHA256(no_such_hash_arg_123)", "no_such_hash_arg_123"),
    ] {
        let bad_upper = format!(
            "level L1\nprotocol P:\n  round 1:\n    A:\n      output {call_expr}\n"
        );
        let diags_upper = check_src(&bad_upper);
        assert!(
            diags_upper.iter().any(|d| d.severity == Severity::Error
                && d.code == "E_NAME_UNDEFINED"
                && d.message.contains(bad_name)),
            "expected E_NAME_UNDEFINED for `{bad_name}` in `output {label}(...)`: {diags_upper:?}"
        );
    }
}

#[test]
fn rt_5_8_reduction_rejects_literal_and_unknown_assumptions() {
    let lit_int = "level L2\nreduction BadRed(ch) for 123:\n  return ch\n";
    assert!(
        has_error_code(&check_src(lit_int), "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH for `reduction ... for 123:`"
    );

    let lit_str = "level L2\nreduction BadRed(ch) for \"Assumption\":\n  return ch\n";
    assert!(
        has_error_code(&check_src(lit_str), "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH for `reduction ... for \"Assumption\":`"
    );

    let unknown_flat = "level L2\nreduction BadRed(ch) for NoSuchAssumptionXYZ:\n  return ch\n";
    let diags_unk = check_src(unknown_flat);
    assert!(
        has_error_code(&diags_unk, "E_PROVER_UNKNOWN_ASSUMPTION"),
        "expected E_PROVER_UNKNOWN_ASSUMPTION for flat reduction with unknown assumption: {diags_unk:?}"
    );

    let valid = r#"
level L2
secparam lambda = 128
algebra G : PrimeOrderGroup(lambda)
reduction GoodRed(ch) for DDH(G):
  return ch
"#;
    let diags_ok = check_src(valid);
    assert!(
        !has_any_code(&diags_ok, "E_PROVER_UNKNOWN_ASSUMPTION")
            && !has_any_code(&diags_ok, "E_TYPE_MISMATCH"),
        "valid `reduction GoodRed(ch) for DDH(G):` must pass: {diags_ok:?}"
    );
}

#[test]
fn rt_5_9_realizes_rejects_literals_in_header_and_misplaced_body() {
    let header_lit = r#"
level L1
protocol P realizes 123:
  parties: A, B
"#;
    let diags_hdr = check_src(header_lit);
    assert!(
        has_error_code(&diags_hdr, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH for header `realizes 123`: {diags_hdr:?}"
    );

    let body_lit = r#"
level L1
protocol P:
  realizes 123
  parties: A, B
  round 1:
    A: output 1
"#;
    let diags_body = check_src(body_lit);
    assert!(
        has_error_code(&diags_body, "E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH for inline `realizes 123`: {diags_body:?}"
    );
}

#[test]
fn rt_5_11_hop_chain_rejects_literal_targets() {
    for bad_target in ["123", "true", "[1, 2]", "\"G1\""] {
        let src = format!(
            "level L3\ntheorem th\n  claim: G0 === G1\nproof:\n  G0 ~> {bad_target} by eq\n"
        );
        let diags = check_src(&src);
        assert!(
            has_error_code(&diags, "E_TYPE_MISMATCH"),
            "expected E_TYPE_MISMATCH for hop target `{bad_target}`: {diags:?}"
        );
    }

    let ok = "level L3\ntheorem th\n  claim: G0 === G1\nproof:\n  G0 ~> G1 by eq\n";
    let diags_ok = check_src(ok);
    assert!(
        !has_error_code(&diags_ok, "E_TYPE_MISMATCH"),
        "identifier hop target `G0 ~> G1 by eq` must pass: {diags_ok:?}"
    );
}

#[test]
fn rt_5_13_refine_duplicates_are_scoped_per_module() {
    let cross_module = r#"
level L1
module M1:
  theorem t
    bound: 1
  refine t:
    target: classical 128 bits
module M2:
  theorem t
    bound: 1
  refine t:
    target: classical 200 bits
"#;
    let diags_ok = check_src(cross_module);
    assert!(
        !has_any_code(&diags_ok, "E_DUPLICATE_DECL"),
        "distinct module-local `refine t:` blocks must not trigger E_DUPLICATE_DECL: {diags_ok:?}"
    );

    let same_module_dup = r#"
level L1
module M1:
  theorem t
    bound: 1
  refine t:
    target: classical 128 bits
  refine t:
    target: classical 200 bits
"#;
    let diags_dup = check_src(same_module_dup);
    assert!(
        has_error_code(&diags_dup, "E_DUPLICATE_DECL"),
        "duplicate `refine t:` blocks in the same module must trigger E_DUPLICATE_DECL: {diags_dup:?}"
    );
}

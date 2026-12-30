//! Wave 0 Track 2 tests: Central Attribute Registry & Attribute Grammar
//! (Spec 14 J.7-4, DCL-02, DCL-03, SYN-04; Spec 13 G11).

use std::path::{Path, PathBuf};

use proofoven_ir::attrs::{
    all_attrs, eval_positive_rational, has_ct_attr, is_valid_allow_tag, lookup_attr, AttrStatus,
    AttrTarget,
};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{parse, Expr, TopDecl, TypeExpr};

fn workspace_root() -> PathBuf {
    // CARGO_MANIFEST_DIR is `<root>/compiler/crates/proofoven-ir`
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn check_src(src: &str) -> (proofoven_ir::TypedIr, Vec<DiagnosticEnvelope>) {
    let ast = parse(src).unwrap_or_else(|errs| {
        panic!("expected source to parse cleanly, got {errs:#?}\n--- source ---\n{src}")
    });
    let res = lower_and_check(ast);
    (res.ir, res.diagnostics)
}

fn attr_diags(diags: &[DiagnosticEnvelope]) -> Vec<&DiagnosticEnvelope> {
    diags
        .iter()
        .filter(|d| {
            matches!(
                d.code.as_str(),
                "E_UNKNOWN_ATTR"
                    | "E_ATTR_INVALID_TARGET"
                    | "E_ATTR_INVALID_ARG"
                    | "E_UNIMPLEMENTED_ATTR"
            )
        })
        .collect()
}

// ---------------------------------------------------------------------------
// 1. DCL-03: Bracket attribute normalization & AES-128 S-box CT propagation
// ---------------------------------------------------------------------------

#[test]
fn dcl03_aes128_bracket_constant_time_sets_bitword_ct_true() {
    let path = workspace_root().join("tests/phase01/algorithms/aes128.oven");
    let src = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let (ir, diags) = check_src(&src);

    let ad = attr_diags(&diags);
    assert!(
        ad.is_empty(),
        "aes128.oven must have zero attribute diagnostics, got: {ad:#?}"
    );

    let aes_sbox = ir
        .bitword_items
        .iter()
        .find(|b| b.name == "aes_sbox")
        .expect("aes_sbox in bitword_items");
    assert!(
        aes_sbox.constant_time,
        "aes_sbox with [constant_time, ddt, lat] must have BitWordItem.constant_time == true"
    );

    let aes_inv_sbox = ir
        .bitword_items
        .iter()
        .find(|b| b.name == "aes_inv_sbox")
        .expect("aes_inv_sbox in bitword_items");
    assert!(
        aes_inv_sbox.constant_time,
        "aes_inv_sbox with [constant_time] must have BitWordItem.constant_time == true"
    );

    // Also verify aes_inv_sbox return type is `Byte` (not misparsed as `Byte[constant_time]`).
    let inv_decl = ir
        .ast
        .items
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::SBox { name, ret, attrs, .. } if name == "aes_inv_sbox" => {
                Some((ret.as_ref(), attrs.as_slice()))
            }
            _ => None,
        })
        .expect("aes_inv_sbox TopDecl::SBox");
    assert!(
        matches!(
            inv_decl.0,
            Some(TypeExpr::Named { path, args }) if path == &["Byte"] && args.is_empty()
        ),
        "aes_inv_sbox return type must be Named(Byte), got: {:?}",
        inv_decl.0
    );
    assert_eq!(inv_decl.1.len(), 1);
    assert_eq!(inv_decl.1[0].name, "constant_time");
    assert!(inv_decl.1[0].args.is_empty());
}

#[test]
fn dcl03_bracket_attrs_normalize_to_real_attr_names() {
    let src = r#"
[constant_time]
fn f_bracket_ct(x: Byte) -> Byte:
  return x

[ct]
fn f_bracket_short(x: Byte) -> Byte:
  return x

[constant_time, ddt]
sbox s_pair(x: Byte) -> Byte = [0x00, 0x01]

[latex(fig = "fig:norm", style = "cryptocode")]
protocol P_Norm:
  round 1:
    A: x = 1
    A -> B: x
    B: output x
"#;
    let (ir, diags) = check_src(src);
    assert!(
        attr_diags(&diags).is_empty(),
        "normalized bracket attrs must validate cleanly, got: {diags:#?}"
    );

    for name in ["f_bracket_ct", "f_bracket_short", "s_pair"] {
        let item = ir
            .bitword_items
            .iter()
            .find(|b| b.name == name)
            .unwrap_or_else(|| panic!("expected {name} in bitword_items"));
        assert!(item.constant_time, "expected {name} constant_time == true");
    }

    // Verify no AST attribute has an empty `name`.
    for item in &ir.ast.items {
        let attrs = match &item.node {
            TopDecl::Fn { attrs, .. }
            | TopDecl::SBox { attrs, .. }
            | TopDecl::Protocol { attrs, .. } => attrs.as_slice(),
            _ => &[],
        };
        for a in attrs {
            assert!(
                !a.name.is_empty(),
                "normalized bracket attribute must never have empty name: {a:?}"
            );
        }
    }

    // Verify `[constant_time, ddt]` split into two distinct Attr entries.
    let sbox_attrs = ir
        .ast
        .items
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::SBox { name, attrs, .. } if name == "s_pair" => Some(attrs),
            _ => None,
        })
        .expect("s_pair sbox");
    let names: Vec<&str> = sbox_attrs.iter().map(|a| a.name.as_str()).collect();
    assert_eq!(names, vec!["constant_time", "ddt"]);
    assert!(has_ct_attr(sbox_attrs));
}

#[test]
fn dcl03_bracket_ct_triggers_secret_branch_check() {
    let src = r#"
[constant_time]
fn bad_ct(secret: Byte) -> Byte:
  if secret == 0:
    return 1
  return 0
"#;
    let (_, diags) = check_src(src);
    assert!(
        diags.iter().any(|d| d.code == "E_TYPE_SECRET_BRANCH"),
        "[constant_time] must enforce constant-time checks, got: {diags:#?}"
    );
    assert!(
        attr_diags(&diags).is_empty(),
        "valid [constant_time] must have no attr errors, got: {diags:#?}"
    );
}

// ---------------------------------------------------------------------------
// 2. DCL-02: Central registry, `@foo(constant_time)` non-CT, closed `@allow`
// ---------------------------------------------------------------------------

#[test]
fn dcl02_unknown_attr_and_foo_constant_time_does_not_trigger_ct() {
    let src = r#"
@foo(constant_time)
fn not_ct(secret: Byte) -> Byte:
  if secret == 0:
    return 1
  return 0
"#;
    let (ir, diags) = check_src(src);

    // Must NOT trigger constant-time analysis or set BitWordItem.constant_time.
    assert!(
        !diags.iter().any(|d| d.code == "E_TYPE_SECRET_BRANCH"),
        "@foo(constant_time) must NOT trigger CT analysis, got: {diags:#?}"
    );
    let bw = ir.bitword_items.iter().find(|b| b.name == "not_ct").expect("not_ct");
    assert!(
        !bw.constant_time,
        "@foo(constant_time) must NOT set BitWordItem.constant_time"
    );

    // Must emit E_UNKNOWN_ATTR (Raw).
    let unk = diags
        .iter()
        .find(|d| d.code == "E_UNKNOWN_ATTR")
        .unwrap_or_else(|| panic!("expected E_UNKNOWN_ATTR for @foo, got: {diags:#?}"));
    assert_eq!(unk.verdict_impact, OvenVerdict::Raw);
    assert!(unk.message.contains("foo"));
}

#[test]
fn dcl02_unknown_attr_and_did_you_mean_suggestion() {
    let src = r#"
@whatever_tag
fn f1(x: Int) -> Int:
  return x

@constant_tim
fn f2(x: Byte) -> Byte:
  return x
"#;
    let (_, diags) = check_src(src);
    let unknowns: Vec<_> = diags
        .iter()
        .filter(|d| d.code == "E_UNKNOWN_ATTR")
        .collect();
    assert_eq!(unknowns.len(), 2, "expected 2 E_UNKNOWN_ATTR, got: {diags:#?}");
    assert!(unknowns.iter().all(|d| d.verdict_impact == OvenVerdict::Raw));

    let typo = unknowns
        .iter()
        .find(|d| d.message.contains("constant_tim"))
        .expect("typo diagnostic");
    assert!(
        typo.repair_recipe
            .iter()
            .any(|r| r.contains("@constant_time")),
        "expected did-you-mean suggestion for @constant_time, got: {:?}",
        typo.repair_recipe
    );
}

#[test]
fn dcl02_closed_allow_set_and_const_leading_allow() {
    // 1. Unknown @allow tag on fn, level, import, and const all emit E_ATTR_INVALID_ARG.
    for (label, src) in [
        ("fn", "@allow(does_not_exist)\nfn f(): return 1\n"),
        ("level", "@allow(does_not_exist)\nlevel L1\nfn f(): return 1\n"),
        ("import", "@allow(does_not_exist)\nimport std.text.Hex\n"),
        ("const", "@allow(does_not_exist)\nconst K = 42\n"),
        ("bracket_const", "[allow(does_not_exist)]\nconst K = 42\n"),
    ] {
        let (_, diags) = check_src(src);
        let invalid = diags
            .iter()
            .find(|d| d.code == "E_ATTR_INVALID_ARG")
            .unwrap_or_else(|| {
                panic!("expected E_ATTR_INVALID_ARG for `{label}` case, got: {diags:#?}")
            });
        assert_eq!(invalid.verdict_impact, OvenVerdict::Raw);
        assert!(
            invalid.message.contains("does_not_exist"),
            "expected tag name in message for `{label}`: {}",
            invalid.message
        );
    }

    // 2. Valid `@allow(...)` tags before const, level, import, fn, and protocol pass cleanly.
    let valid_src = r#"
@allow(broken_primitive)
level L1

@allow(legacy_primitive)
import std.text.Hex

@allow(legacy_primitive)
const C1 = 1

[allow(legacy_primitive)]
const C2 = 2

@allow(abadi_needham, cbcmac_varlen, unused_assumption, admit, scheme_missing_inverse)
fn ok_fn(x: Int) -> Int:
  return x
"#;
    let (_, diags) = check_src(valid_src);
    assert!(
        attr_diags(&diags).is_empty(),
        "valid @allow tags and leading @allow before const must pass cleanly, got: {diags:#?}"
    );
}

#[test]
fn dcl02_valid_active_attrs_pass_and_invalid_targets_or_args_fail() {
    let valid_src = r#"
@device(cpu)
fn f_cpu(x: Int) -> Int:
  return x

@device(gpu)
fn f_gpu(x: Int) -> Int:
  return x + 1

@device(auto)
fn f_auto(x: Int) -> Int:
  return x + 2

@device(simd)
fn f_simd(x: Int) -> Int:
  return x + 3

@circuit
fn f_circ(x: Int) -> Int:
  return x

@secret
fn f_sec(x: Byte) -> Byte:
  return x

@latex(fig = "fig:test", style = "cryptocode")
@max_concurrency(4)
@concurrent
protocol P_Valid:
  round 1:
    A: x = 1
    A -> B: x
    B: output x
"#;
    let (_, diags) = check_src(valid_src);
    assert!(
        attr_diags(&diags).is_empty(),
        "all valid active attributes must pass cleanly, got: {diags:#?}"
    );

    // Invalid @device target value
    let (_, d_dev) = check_src("@device(quantum_toaster)\nfn f(x: Int): return x\n");
    assert!(
        d_dev
            .iter()
            .any(|d| d.code == "E_ATTR_INVALID_ARG" && d.verdict_impact == OvenVerdict::Raw),
        "expected E_ATTR_INVALID_ARG for @device(quantum_toaster), got: {d_dev:#?}"
    );

    // Invalid @max_concurrency(0)
    let (_, d_mc) = check_src(
        "@max_concurrency(0)\nprotocol P:\n  round 1:\n    A: x = 1\n    A -> B: x\n",
    );
    assert!(
        d_mc.iter()
            .any(|d| d.code == "E_ATTR_INVALID_ARG" && d.verdict_impact == OvenVerdict::Raw),
        "expected E_ATTR_INVALID_ARG for @max_concurrency(0), got: {d_mc:#?}"
    );

    // Invalid target: @concurrent on fn, @constant_time on protocol
    let (_, d_tgt1) = check_src("@concurrent\nfn f(): return 1\n");
    assert!(
        d_tgt1
            .iter()
            .any(|d| d.code == "E_ATTR_INVALID_TARGET" && d.verdict_impact == OvenVerdict::Raw),
        "expected E_ATTR_INVALID_TARGET for @concurrent on fn, got: {d_tgt1:#?}"
    );

    let (_, d_tgt2) =
        check_src("@constant_time\nprotocol P:\n  round 1:\n    A: x = 1\n    A -> B: x\n");
    assert!(
        d_tgt2
            .iter()
            .any(|d| d.code == "E_ATTR_INVALID_TARGET" && d.verdict_impact == OvenVerdict::Raw),
        "expected E_ATTR_INVALID_TARGET for @constant_time on protocol, got: {d_tgt2:#?}"
    );
}

// ---------------------------------------------------------------------------
// 3. G11: Phase 11 reserved attributes & typed argument schemas
// ---------------------------------------------------------------------------

#[test]
fn g11_phase11_reserved_attrs_emit_unimplemented_attr() {
    // Active in Wave 4 (Phase 11 Steps 2-3): must NOT emit E_UNIMPLEMENTED_ATTR.
    let active_cases = [
        (
            "one_way on scheme",
            "@one_way\nscheme H:\n  fn hash(m): return m\n",
        ),
        (
            "one_way on fn",
            "@one_way\nfn hash(m): return m\n",
        ),
        (
            "roles on fn",
            "@roles(msg = \"pt\", ct = [\"c1\", \"c2\"])\nfn encrypt(pt, k): return (pt, k)\n",
        ),
        (
            "correctness 2^-128",
            "@correctness(delta = 2^-128)\nscheme LWE:\n  fn enc(m): return m\n",
        ),
        (
            "correctness 1 / 1024",
            "@correctness(delta = 1 / 1024)\nscheme LWE2:\n  fn enc(m): return m\n",
        ),
        (
            "auto_test",
            "@auto_test(trials = 1000)\nscheme S1:\n  fn enc(m): return m\n",
        ),
        (
            "no_auto_test",
            "@no_auto_test\nscheme S2:\n  fn enc(m): return m\n",
        ),
    ];
    for (label, src) in active_cases {
        let (_, diags) = check_src(src);
        assert!(
            !diags.iter().any(|d| d.code == "E_UNIMPLEMENTED_ATTR" || d.code == "E_UNKNOWN_ATTR" || d.code == "E_ATTR_INVALID_ARG"),
            "active Wave 4 attr `{label}` must be accepted cleanly, got: {diags:#?}"
        );
    }

    // Phase 11 Step 5: `@inverse` is now active and accepted cleanly.
    let (_, inv_diags) = check_src(
        "fn enc(c: Byte) -> Byte: return c\n@inverse(enc)\nfn dec(c: Byte) -> Byte: return c\n",
    );
    assert!(
        !inv_diags.iter().any(|d| d.code == "E_UNIMPLEMENTED_ATTR"),
        "@inverse must be Active (no E_UNIMPLEMENTED_ATTR), got: {inv_diags:#?}"
    );
    assert!(
        inv_diags.is_empty(),
        "valid @inverse pair should typecheck cleanly, got: {inv_diags:#?}"
    );
}

#[test]
fn g11_malformed_phase11_attr_args_and_targets_emit_raw_errors() {
    let invalid_arg_cases = [
        (
            "auto_test trials = 0",
            "@auto_test(trials = 0)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "auto_test trials = -10",
            "@auto_test(trials = -10)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness float delta",
            "@correctness(delta = 0.001)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness zero delta",
            "@correctness(delta = 0)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness negative delta",
            "@correctness(delta = -2^-128)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness delta == 1",
            "@correctness(delta = 1)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness delta > 1",
            "@correctness(delta = 100)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness delta rational > 1",
            "@correctness(delta = 3 / 2)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness div by zero",
            "@correctness(delta = 1 / 0)\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "correctness string delta",
            "@correctness(delta = \"2^-128\")\nscheme S:\n  fn f(x): return x\n",
        ),
        (
            "roles non-string value",
            "@roles(msg = 123)\nfn f(pt): return pt\n",
        ),
        (
            "roles unknown key",
            "@roles(bogus = \"pt\")\nfn f(pt): return pt\n",
        ),
        (
            "roles empty list",
            "@roles(ct = [])\nfn f(pt): return pt\n",
        ),
        (
            "inverse non-ident",
            "@inverse(42)\nfn dec(c): return c\n",
        ),
        (
            "one_way with extra arg",
            "@one_way(true)\nfn h(x): return x\n",
        ),
        (
            "no_auto_test with extra arg",
            "@no_auto_test(1)\nscheme S:\n  fn f(x): return x\n",
        ),
    ];

    for (label, src) in invalid_arg_cases {
        let (_, diags) = check_src(src);
        assert!(
            diags
                .iter()
                .any(|d| d.code == "E_ATTR_INVALID_ARG" && d.verdict_impact == OvenVerdict::Raw),
            "expected E_ATTR_INVALID_ARG for `{label}`, got: {diags:#?}"
        );
        assert!(
            !diags.iter().any(|d| d.code == "E_UNIMPLEMENTED_ATTR"),
            "malformed `{label}` must report E_ATTR_INVALID_ARG instead of E_UNIMPLEMENTED_ATTR, got: {diags:#?}"
        );
    }

    // Wrong targets on Phase 11 attributes
    let invalid_target_cases = [
        "@correctness(delta = 2^-128)\nfn f(x): return x\n",
        "@auto_test(trials = 100)\nfn f(x): return x\n",
        "@no_auto_test\nfn f(x): return x\n",
        "@roles(msg = \"pt\")\nscheme S:\n  fn f(pt): return pt\n",
        "@inverse(enc)\nscheme S:\n  fn f(x): return x\n",
    ];
    for src in invalid_target_cases {
        let (_, diags) = check_src(src);
        assert!(
            diags
                .iter()
                .any(|d| d.code == "E_ATTR_INVALID_TARGET" && d.verdict_impact == OvenVerdict::Raw),
            "expected E_ATTR_INVALID_TARGET for:\n{src}\ngot: {diags:#?}"
        );
    }
}

#[test]
fn g11_exact_rational_evaluator_edge_cases() {
    for good in ["2^-128", "2^-256", "1 / 1024", "(1 / 2)^64", "3 / 2^128", "1"] {
        let expr = proofoven_syntax::parse_expr(good).expect("parse good rational");
        assert!(
            eval_positive_rational(&expr.node).is_ok(),
            "expected `{good}` to evaluate as an exact positive rational"
        );
    }
    for bad in ["0", "-1", "-2^-128", "0.001", "1 / 0", "0^-1", "1 - 1", "\"1/2\"", "x"] {
        let expr = proofoven_syntax::parse_expr(bad).expect("parse bad rational");
        assert!(
            eval_positive_rational(&expr.node).is_err(),
            "expected `{bad}` to be rejected as a positive exact rational"
        );
    }
}

// ---------------------------------------------------------------------------
// 4. SYN-04: Type-attribute bracket heuristic
// ---------------------------------------------------------------------------

#[test]
fn syn04_type_attr_brackets_do_not_misparse_as_array_types() {
    let src = r#"
fn f(x: Byte [constant_time, ddt]) -> Byte:
  return x

fn g(y: Byte [constant_time]) -> Byte:
  return y

fn h(a: Byte[16], b: Byte[n], c: Elem[*]) -> Byte[16]:
  return a

fn ret_ct(x: Byte) -> Byte [constant_time]:
  return x
"#;
    let (ir, diags) = check_src(src);
    assert!(
        attr_diags(&diags).is_empty(),
        "SYN-04 fixtures must have zero attribute diagnostics, got: {diags:#?}"
    );

    let find_fn = |fname: &str| {
        ir.ast
            .items
            .iter()
            .find_map(|d| match &d.node {
                TopDecl::Fn {
                    name,
                    params,
                    ret,
                    attrs,
                    ..
                } if name == fname => Some((params.as_slice(), ret.as_ref(), attrs.as_slice())),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing fn {fname}"))
    };

    // `f(x: Byte [constant_time, ddt])`: x.ty must be Named("Byte"), NOT Array!
    let (f_params, _, _) = find_fn("f");
    assert!(
        matches!(
            &f_params[0].ty,
            Some(TypeExpr::Named { path, args }) if path == &["Byte"] && args.is_empty()
        ),
        "f.x must be Named(Byte), got: {:?}",
        f_params[0].ty
    );

    // `g(y: Byte [constant_time])`: y.ty must be Named("Byte"), NOT Array(Byte, constant_time)!
    let (g_params, _, _) = find_fn("g");
    assert!(
        matches!(
            &g_params[0].ty,
            Some(TypeExpr::Named { path, args }) if path == &["Byte"] && args.is_empty()
        ),
        "g.y must be Named(Byte), got: {:?}",
        g_params[0].ty
    );

    // `h(a: Byte[16], b: Byte[n], c: Elem[*])`: adjacent brackets remain Array types!
    let (h_params, h_ret, _) = find_fn("h");
    assert!(
        matches!(
            &h_params[0].ty,
            Some(TypeExpr::Array { len: Some(len_expr), .. }) if matches!(len_expr.node, Expr::Int(16))
        ),
        "h.a must be Byte[16], got: {:?}",
        h_params[0].ty
    );
    assert!(
        matches!(
            &h_params[1].ty,
            Some(TypeExpr::Array { len: Some(len_expr), .. }) if matches!(&len_expr.node, Expr::Ident(s) if s == "n")
        ),
        "h.b must be Byte[n], got: {:?}",
        h_params[1].ty
    );
    assert!(
        matches!(&h_params[2].ty, Some(TypeExpr::Array { len: None, .. })),
        "h.c must be Elem[*], got: {:?}",
        h_params[2].ty
    );
    assert!(
        matches!(
            h_ret,
            Some(TypeExpr::Array { len: Some(len_expr), .. }) if matches!(len_expr.node, Expr::Int(16))
        ),
        "h return type must be Byte[16], got: {h_ret:?}"
    );

    // `ret_ct(x: Byte) -> Byte [constant_time]` sets constant_time on the function!
    let (_, ret_ct_ret, ret_ct_attrs) = find_fn("ret_ct");
    assert!(
        matches!(
            ret_ct_ret,
            Some(TypeExpr::Named { path, args }) if path == &["Byte"] && args.is_empty()
        ),
        "ret_ct return type must be Named(Byte), got: {ret_ct_ret:?}"
    );
    assert!(has_ct_attr(ret_ct_attrs));
    let bw_ret_ct = ir
        .bitword_items
        .iter()
        .find(|b| b.name == "ret_ct")
        .expect("ret_ct in bitword_items");
    assert!(bw_ret_ct.constant_time);
}

// ---------------------------------------------------------------------------
// 5. Registry metadata invariants
// ---------------------------------------------------------------------------

#[test]
fn registry_metadata_invariants() {
    let specs = all_attrs();
    assert!(!specs.is_empty());

    // All names must be unique and lookup_attr must round-trip.
    let mut seen = std::collections::BTreeSet::new();
    for spec in specs {
        assert!(
            seen.insert(spec.name),
            "duplicate attribute in registry: {}",
            spec.name
        );
        assert_eq!(lookup_attr(spec.name), Some(spec));
        assert_ne!(spec.targets, AttrTarget::EMPTY);
    }

    // Verify Phase 11 Step 2-3 attrs are Active and Step 5 attr (`inverse`) remains Reserved.
    for name in ["one_way", "roles", "correctness", "auto_test", "no_auto_test"] {
        let spec = lookup_attr(name).unwrap_or_else(|| panic!("missing active attr `{name}`"));
        assert!(
            matches!(spec.status, AttrStatus::Active),
            "`{name}` must be Active in Wave 4, got: {:?}",
            spec.status
        );
    }
    let inv_spec = lookup_attr("inverse").expect("missing active attr `inverse`");
    assert!(
        matches!(inv_spec.status, AttrStatus::Active),
        "`inverse` must be Active after Step 5, got: {:?}",
        inv_spec.status
    );

    // Closed allow-tag set sanity.
    assert!(is_valid_allow_tag("legacy_primitive"));
    assert!(is_valid_allow_tag("broken_primitive"));
    assert!(is_valid_allow_tag("abadi_needham"));
    assert!(is_valid_allow_tag("scheme_missing_inverse"));
    assert!(!is_valid_allow_tag("does_not_exist"));
}

// ---------------------------------------------------------------------------
// 6. Full `.oven` corpus regression sweep (zero false positives)
// ---------------------------------------------------------------------------

fn collect_oven_files(dir: &Path, skip_subdir: Option<&str>, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if let Some(skip) = skip_subdir {
                if path.file_name().and_then(|s| s.to_str()) == Some(skip) {
                    continue;
                }
            }
            collect_oven_files(&path, skip_subdir, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("oven") {
            out.push(path);
        }
    }
}

#[test]
fn corpus_zero_false_positive_attr_diagnostics() {
    let root = workspace_root();
    let mut files = Vec::new();
    // Exclude `tests/audit/`, which holds intentional red-team negative repro fixtures
    // (verified individually in `audit_repro_fixtures_emit_expected_attr_diagnostics`).
    collect_oven_files(&root.join("tests"), Some("audit"), &mut files);
    collect_oven_files(&root.join("benchmarks"), None, &mut files);
    collect_oven_files(
        &root.join("compiler/crates/proofoven-eval/stdlib"),
        None,
        &mut files,
    );
    files.sort();

    assert!(
        files.len() >= 150,
        "expected >= 150 corpus .oven files, found {}",
        files.len()
    );

    let mut checked = 0usize;
    let mut failures = Vec::new();
    for path in &files {
        let src = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let Ok(ast) = parse(&src) else {
            // Skip intentional syntax-error fixtures (e.g. b02b_vigenere_ind_eav_claim.oven).
            continue;
        };
        checked += 1;
        let res = lower_and_check(ast);
        let bad = attr_diags(&res.diagnostics);
        if !bad.is_empty() {
            failures.push(format!("{}: {bad:#?}", path.display()));
        }
    }

    assert!(checked >= 150, "expected >= 150 parsed corpus files, got {checked}");
    assert!(
        failures.is_empty(),
        "corpus files produced unexpected attribute diagnostics:\n{}",
        failures.join("\n")
    );
}

#[test]
fn audit_repro_fixtures_emit_expected_attr_diagnostics() {
    let root = workspace_root();

    // Audit repros that must pass cleanly after DCL-02/DCL-03/SYN-04:
    for rel in [
        "tests/audit/audit-1/attr_on_const.oven",
        "tests/audit/audit-1/garr.oven",
        "tests/audit/audit-1/space_type_attr.oven",
        "tests/audit/audit-1/attr_ct3.oven",
        "tests/audit/audit-3/t17.oven",
    ] {
        let src = std::fs::read_to_string(root.join(rel)).expect("read audit fixture");
        let (_, diags) = check_src(&src);
        assert!(
            attr_diags(&diags).is_empty(),
            "expected `{rel}` to have zero attribute errors, got: {diags:#?}"
        );
    }

    // `audit-1/chk.oven`: `@allow(legacy_primitive)` on `const` passes, `@laetx` suggests `@latex`.
    let chk_src =
        std::fs::read_to_string(root.join("tests/audit/audit-1/chk.oven")).expect("read chk.oven");
    let (_, chk_diags) = check_src(&chk_src);
    assert!(
        chk_diags
            .iter()
            .any(|d| d.code == "E_UNKNOWN_ATTR" && d.repair_recipe.iter().any(|r| r.contains("@latex"))),
        "expected E_UNKNOWN_ATTR suggesting @latex for chk.oven, got: {chk_diags:#?}"
    );

    // `audit-3/t13.oven`: `@allow(does_not_exist)` -> E_ATTR_INVALID_ARG, `whatever_tag` -> E_UNKNOWN_ATTR.
    let t13_src =
        std::fs::read_to_string(root.join("tests/audit/audit-3/t13.oven")).expect("read t13.oven");
    let (_, t13_diags) = check_src(&t13_src);
    assert!(t13_diags.iter().any(|d| d.code == "E_ATTR_INVALID_ARG"));
    assert!(t13_diags.iter().any(|d| d.code == "E_UNKNOWN_ATTR"));

    // `audit-3/t15.oven`: `@inverse(a)` is now active; `@one_way`, `@latex` & `@allow(scheme_missing_inverse)` active.
    let t15_src =
        std::fs::read_to_string(root.join("tests/audit/audit-3/t15.oven")).expect("read t15.oven");
    let (_, t15_diags) = check_src(&t15_src);
    assert!(
        !t15_diags.iter().any(|d| d.code == "E_UNIMPLEMENTED_ATTR"),
        "@inverse must be active for t15.oven, got: {t15_diags:#?}"
    );
    // `audit-3/t16.oven`: `@inverse(a)` references an unknown function -> E_INVERSE_NOT_FOUND.
    let t16_src =
        std::fs::read_to_string(root.join("tests/audit/audit-3/t16.oven")).expect("read t16.oven");
    let (_, t16_diags) = check_src(&t16_src);
    assert!(
        t16_diags.iter().any(|d| d.code == "E_INVERSE_NOT_FOUND"),
        "unknown @inverse target in t16.oven must emit E_INVERSE_NOT_FOUND, got: {t16_diags:#?}"
    );

    // Scenario unknown inline bracket attribute `[seed = 1, zorp = 2]` catches `zorp` as E_UNKNOWN_ATTR.
    let sc_src = r#"
fn f(x):
  return x + 1
scenario "s" for f [seed = 1, zorp = 2]:
  inputs:
    x = 1
  expect: no_abort
"#;
    let (_, sc_diags) = check_src(sc_src);
    assert!(
        sc_diags
            .iter()
            .any(|d| d.code == "E_UNKNOWN_ATTR" && d.message.contains("zorp")),
        "expected E_UNKNOWN_ATTR for unknown scenario attr `zorp`, got: {sc_diags:#?}"
    );
}
